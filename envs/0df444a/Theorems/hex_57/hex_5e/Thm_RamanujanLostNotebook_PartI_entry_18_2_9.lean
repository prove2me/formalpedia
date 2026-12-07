-- Prove2me | Theorems.hex_57.hex_5e.Thm_RamanujanLostNotebook_PartI_entry_18_2_9
-- name    : RamanujanLostNotebook.PartI.entry_18_2_9
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:38:20.82081+00:00
-- url     : https://prove2.me/theorems/575e9333-6d02-4787-84dc-0523ba937cdc
-- title:
--   Cubic theta square
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and a(q)^2=1+12∑_{n≥1}χ₀,₃(n)nq^n/(1-q^n). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.9, p. 402, eq. (1.82); (3.32).

import Mathlib
import Definitions.hex_17.hex_1e.Def_RamanujanLostNotebook_PartI_ch18_ch18CubicTheta
import Definitions.hex_4e.hex_e4.Def_RamanujanLostNotebook_PartI_ch18_ch18Principal

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_9 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Principal 3 (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      ch18CubicTheta q ^ 2 = 1 + 12 * ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
