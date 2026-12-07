-- Prove2me | Theorems.hex_a1.hex_64.Thm_RamanujanLostNotebook_PartI_entry_18_2_21
-- name    : RamanujanLostNotebook.PartI.entry_18_2_21
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:39:17.469822+00:00
-- url     : https://prove2.me/theorems/a164f49b-ed05-4914-b748-5bc1a2682a2a
-- title:
--   Companion cubic Euler quotient
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and qf(-q⁹)^3/f(-q³)=∑_{n≥1}(n/3)q^n/(1-q^n)-∑_{n≥1}(n/3)q^(3n)/(1-q^(3n)). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.21, p. 406, eq. (1.42); (3.72).

import Mathlib
import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_21 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))
    let s2 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (3 * (n + 1)) / (1 - q ^ (3 * (n + 1)))
    Summable s1 ∧
      Summable s2 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      (∀ n : ℕ, (1 - q ^ (3 * (n + 1))) ≠ 0) ∧
      eulerF (q ^ 3) ≠ 0 ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q ^ 9) ^ (n + 1)) ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q ^ 3) ^ (n + 1)) ∧
      q * eulerF (q ^ 9) ^ 3 / eulerF (q ^ 3) = (∑' n : ℕ, s1 n) - (∑' n : ℕ, s2 n) := by sorry
end RamanujanLostNotebook.PartI
