-- Prove2me | Theorems.hex_91.hex_fb.Thm_RamanujanLostNotebook_PartI_entry_18_2_8
-- name    : RamanujanLostNotebook.PartI.entry_18_2_8
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:37:58.086743+00:00
-- url     : https://prove2.me/theorems/91fbc5d2-b530-4d4b-85d7-b14db9a842ad
-- title:
--   Cubic theta character expansion
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and a(q)=1+6∑_{n≥1}(n/3)q^n/(1-q^n). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.8, p. 402, eq. (1.81); (3.31).

import Mathlib
import Definitions.hex_17.hex_1e.Def_RamanujanLostNotebook_PartI_ch18_ch18CubicTheta
import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_8 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      ch18CubicTheta q = 1 + 6 * ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
