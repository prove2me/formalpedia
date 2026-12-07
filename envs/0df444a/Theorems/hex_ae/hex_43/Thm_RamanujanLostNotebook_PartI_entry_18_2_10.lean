-- Prove2me | Theorems.hex_ae.hex_43.Thm_RamanujanLostNotebook_PartI_entry_18_2_10
-- name    : RamanujanLostNotebook.PartI.entry_18_2_10
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:38:55.566878+00:00
-- url     : https://prove2.me/theorems/ae43365f-de71-4950-9b14-8a4f0ea8d8e1
-- title:
--   Cubic theta cube
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and a(q)^3=1-9∑_{n≥1}(n/3)n²q^n/(1-q^n)+27∑_{n≥1}n²q^n/(1+q^n+q^(2n)). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.10, p. 402, eq. (18.2.9); manuscript (1.83), (3.33).

import Mathlib
import Definitions.hex_17.hex_1e.Def_RamanujanLostNotebook_PartI_ch18_ch18CubicTheta
import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_10 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 * q ^ (n + 1) / (1 - q ^ (n + 1))
    let s2 : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ 2 * q ^ (n + 1) / (1 + q ^ (n + 1) + q ^ (2 * (n + 1)))
    Summable s1 ∧
      Summable s2 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      (∀ n : ℕ, (1 + q ^ (n + 1) + q ^ (2 * (n + 1))) ≠ 0) ∧
      ch18CubicTheta q ^ 3 = 1 - 9 * (∑' n : ℕ, s1 n) + 27 * (∑' n : ℕ, s2 n) := by sorry
end RamanujanLostNotebook.PartI
