-- Prove2me | Theorems.hex_ab.hex_dc.Thm_RamanujanLostNotebook_PartI_entry_18_2_13
-- name    : RamanujanLostNotebook.PartI.entry_18_2_13
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:38:46.708979+00:00
-- url     : https://prove2.me/theorems/abdcc6a6-78ef-4e49-9b63-8058eec19ff1
-- title:
--   Discriminant-seven product of psi
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and qψ(q)ψ(q⁷)=∑_{n≥0}((2n+1)/7)q^(2n+1)/(1-q^(2n+1)). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.13, p. 404, eq. (1.72).

import Mathlib
import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_13 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 7 (2 * n + 1) : ℂ) * q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (2 * n + 1)) ≠ 0) ∧
      q * thetaPsi (q) * thetaPsi (q ^ 7) = ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
