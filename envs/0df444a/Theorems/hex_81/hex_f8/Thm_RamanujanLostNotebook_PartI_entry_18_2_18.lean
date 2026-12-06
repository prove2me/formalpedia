-- Prove2me | Theorems.hex_81.hex_f8.Thm_RamanujanLostNotebook_PartI_entry_18_2_18
-- name    : RamanujanLostNotebook.PartI.entry_18_2_18
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:37:32.87286+00:00
-- url     : https://prove2.me/theorems/81f8c45c-2e5b-489f-aebe-b1940692b930
-- title:
--   Psi cube quotient
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and ψ(q)^3/ψ(q³)=1+3∑_{n≥0}[q^(6n+1)/(1-q^(6n+1))-q^(6n+5)/(1-q^(6n+5))]. Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.18, p. 405, eq. (1.31); (3.61).

import Mathlib
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_18 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => q ^ (6 * n + 1) / (1 - q ^ (6 * n + 1))
    let s2 : ℕ → ℂ := fun n => q ^ (6 * n + 5) / (1 - q ^ (6 * n + 5))
    Summable s1 ∧
      Summable s2 ∧
      (∀ n : ℕ, (1 - q ^ (6 * n + 1)) ≠ 0) ∧
      (∀ n : ℕ, (1 - q ^ (6 * n + 5)) ≠ 0) ∧
      thetaPsi (q ^ 3) ≠ 0 ∧
      thetaPsi (q) ^ 3 / thetaPsi (q ^ 3) = 1 + 3 * ((∑' n : ℕ, s1 n) - (∑' n : ℕ, s2 n)) := by sorry
end RamanujanLostNotebook.PartI
