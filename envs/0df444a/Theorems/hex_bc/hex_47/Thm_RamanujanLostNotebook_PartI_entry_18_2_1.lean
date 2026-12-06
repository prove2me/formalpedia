-- Prove2me | Theorems.hex_bc.hex_47.Thm_RamanujanLostNotebook_PartI_entry_18_2_1
-- name    : RamanujanLostNotebook.PartI.entry_18_2_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:38:24.936107+00:00
-- url     : https://prove2.me/theorems/bc474e06-a189-4425-84aa-222b613091c3
-- title:
--   Four-square theta power
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and φ(q)^4 = 1+8∑_{n≥1}n q^n/(1+(-q)^n). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.1, p. 396, eq. (3.12).

import Mathlib
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_1 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 + (-q) ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 + (-q) ^ (n + 1)) ≠ 0) ∧
      thetaPhi (q) ^ 4 = 1 + 8 * ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
