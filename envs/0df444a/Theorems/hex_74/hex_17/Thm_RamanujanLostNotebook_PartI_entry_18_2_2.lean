-- Prove2me | Theorems.hex_74.hex_17.Thm_RamanujanLostNotebook_PartI_entry_18_2_2
-- name    : RamanujanLostNotebook.PartI.entry_18_2_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:37:51.690685+00:00
-- url     : https://prove2.me/theorems/7417ae2a-a03c-4a81-a133-dfb02670ae29
-- title:
--   Six-square theta power
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and φ(q)^6 = 1-4∑_{n≥0}(-1)^n(2n+1)^2 q^(2n+1)/(1-q^(2n+1))+16∑_{n≥1}n²q^n/(1+q^(2n)). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.2, p. 396, eq. (1.13); (3.13).

import Mathlib
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_2 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * ((2 * n + 1 : ℕ) : ℂ) ^ 2 * q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1))
    let s2 : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ 2 * q ^ (n + 1) / (1 + q ^ (2 * (n + 1)))
    Summable s1 ∧
      Summable s2 ∧
      (∀ n : ℕ, (1 - q ^ (2 * n + 1)) ≠ 0) ∧
      (∀ n : ℕ, (1 + q ^ (2 * (n + 1))) ≠ 0) ∧
      thetaPhi (q) ^ 6 = 1 - 4 * (∑' n : ℕ, s1 n) + 16 * (∑' n : ℕ, s2 n) := by sorry
end RamanujanLostNotebook.PartI
