-- Prove2me | Theorems.hex_81.hex_2c.Thm_RamanujanLostNotebook_PartI_entry_18_2_15
-- name    : RamanujanLostNotebook.PartI.entry_18_2_15
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:38:37.753132+00:00
-- url     : https://prove2.me/theorems/812c4196-4e50-40d6-9a08-63a851b11dbb
-- title:
--   Square of the discriminant-seven theta
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and T(q)^2=1+4∑_{n≥1}χ₀,₇(n)nq^n/(1-q^n). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.15, p. 405, eq. (1.92); (3.42).

import Mathlib
import Definitions.hex_4e.hex_e4.Def_RamanujanLostNotebook_PartI_ch18_ch18Principal
import Definitions.hex_52.hex_ed.Def_RamanujanLostNotebook_PartI_ch18_ch18Theta7

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_15 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Principal 7 (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      ch18Theta7 q ^ 2 = 1 + 4 * ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
