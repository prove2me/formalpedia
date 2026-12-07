-- Prove2me | Theorems.hex_7e.hex_a7.Thm_RamanujanLostNotebook_PartI_entry_18_2_3
-- name    : RamanujanLostNotebook.PartI.entry_18_2_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:38:31.944851+00:00
-- url     : https://prove2.me/theorems/7ea7bad3-1aff-476b-89d5-2b7db778bdc6
-- title:
--   Eight-square theta power
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and φ(q)^8 = 1+16∑_{n≥1}n³q^n/(1-(-q)^n). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.3, p. 397, eq. (1.14); (3.14).

import Mathlib
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_3 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ 3 * q ^ (n + 1) / (1 - (-q) ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - (-q) ^ (n + 1)) ≠ 0) ∧
      thetaPhi (q) ^ 8 = 1 + 16 * ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
