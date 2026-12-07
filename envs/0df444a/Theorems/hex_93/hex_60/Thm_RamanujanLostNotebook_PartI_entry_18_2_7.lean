-- Prove2me | Theorems.hex_93.hex_60.Thm_RamanujanLostNotebook_PartI_entry_18_2_7
-- name    : RamanujanLostNotebook.PartI.entry_18_2_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:38:56.740079+00:00
-- url     : https://prove2.me/theorems/93605ffc-8725-473a-afaf-45342eb8ef47
-- title:
--   Eight-triangle Lambert series
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and qψ(q)^8 = ∑_{n≥1}n³q^n/(1-q^(2n)). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.7, p. 401, eq. (3.24).

import Mathlib
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_7 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ 3 * q ^ (n + 1) / (1 - q ^ (2 * (n + 1)))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (2 * (n + 1))) ≠ 0) ∧
      q * thetaPsi (q) ^ 8 = ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
