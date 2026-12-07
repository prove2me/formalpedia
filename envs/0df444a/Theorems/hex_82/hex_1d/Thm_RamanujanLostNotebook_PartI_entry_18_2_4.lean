-- Prove2me | Theorems.hex_82.hex_1d.Thm_RamanujanLostNotebook_PartI_entry_18_2_4
-- name    : RamanujanLostNotebook.PartI.entry_18_2_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:37:39.204165+00:00
-- url     : https://prove2.me/theorems/821dc341-6a5b-4d02-b15f-aa00f1f5080b
-- title:
--   Two-triangle Lambert series
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and ψ(q^4)^2 = ∑_{n≥0}(-1)^n q^(2n)/(1-q^(4n+2)). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p. The editors use q↦q⁴ in the printed Entry on p.397 in place of the fractional-power manuscript variable.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.4, p. 397, eq. (3.21).

import Mathlib
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_4 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * q ^ (2 * n) / (1 - q ^ (4 * n + 2))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (4 * n + 2)) ≠ 0) ∧
      thetaPsi (q ^ 4) ^ 2 = ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
