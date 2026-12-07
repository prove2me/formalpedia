-- Prove2me | Theorems.hex_65.hex_b5.Thm_RamanujanLostNotebook_PartI_entry_18_2_23
-- name    : RamanujanLostNotebook.PartI.entry_18_2_23
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:37:24.926351+00:00
-- url     : https://prove2.me/theorems/65b5cc82-ccde-47ad-85e1-9243f8e4e8af
-- title:
--   Companion quintic Euler quotient
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and qf(-q⁵)^5/f(-q)=∑_{n≥1}(n/5)q^n/(1-q^n)^2. Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.23, p. 407, eq. (1.52); (3.82).

import Mathlib
import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_23 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 5 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1)) ^ 2
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      eulerF (q) ≠ 0 ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q ^ 5) ^ (n + 1)) ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q) ^ (n + 1)) ∧
      q * eulerF (q ^ 5) ^ 5 / eulerF (q) = ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
