-- Prove2me | Theorems.hex_51.hex_6c.Thm_RamanujanLostNotebook_PartI_entry_18_2_11
-- name    : RamanujanLostNotebook.PartI.entry_18_2_11
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:37:51.888644+00:00
-- url     : https://prove2.me/theorems/516cba1b-08ac-4ce2-836c-441ac6770650
-- title:
--   Cubic theta fourth power
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and a(q)^4=1+24∑_{n≥1}n³q^n/(1-q^n)+8∑_{n≥1}(3n)³q^(3n)/(1-q^(3n)). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.11, p. 403, eq. (1.84); (3.34).

import Mathlib
import Definitions.hex_17.hex_1e.Def_RamanujanLostNotebook_PartI_ch18_ch18CubicTheta

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_11 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ 3 * q ^ (n + 1) / (1 - q ^ (n + 1))
    let s2 : ℕ → ℂ := fun n => ((3 * (n + 1) : ℕ) : ℂ) ^ 3 * q ^ (3 * (n + 1)) / (1 - q ^ (3 * (n + 1)))
    Summable s1 ∧
      Summable s2 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      (∀ n : ℕ, (1 - q ^ (3 * (n + 1))) ≠ 0) ∧
      ch18CubicTheta q ^ 4 = 1 + 24 * (∑' n : ℕ, s1 n) + 8 * (∑' n : ℕ, s2 n) := by sorry
end RamanujanLostNotebook.PartI
