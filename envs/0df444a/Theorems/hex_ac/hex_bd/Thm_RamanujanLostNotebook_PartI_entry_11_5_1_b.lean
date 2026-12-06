-- Prove2me | Theorems.hex_ac.hex_bd.Thm_RamanujanLostNotebook_PartI_entry_11_5_1_b
-- name    : RamanujanLostNotebook.PartI.entry_11_5_1_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:29:40.523399+00:00
-- url     : https://prove2.me/theorems/acbd65b4-3e5d-4e03-af79-a948d959f134
-- title:
--   False theta identity (11.5.4)
-- statement:
--   Write (a;b)_m=∏_{k=0}^{m-1}(1-ab^k) and (a;b)_∞=∏_{k≥0}(1-ab^k). G(u)=∑_{m≥0}u^{m²}/(u;u)_m, H(u)=∑_{m≥0}u^{m²+m}/(u;u)_m, phi(u)=∑_{k∈ℤ}u^{k²}, and f(a,b)=∑_{k∈ℤ}a^{k(k+1)/2}b^{k(k-1)/2}. For every complex q with |q|<1, ∑ (-1)^n(-q;q²)_n q^{n(n+3)/2}/(q^{n+1};q)_{n+1}=∑ (-1)^n q^{4n²+3n}(1+q^{2n+1}). All unilateral sums start at n=0, both sides converge absolutely, and all displayed denominators are nonzero. Differs from the printed source: we make the implicit analytic domain |q|<1 explicit, require absolute convergence in the conclusion via HasSum, and assert all displayed denominators are nonzero; these semantic conditions are our additions, with no change to the formula.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit analytic domain |q|<1 explicit, require absolute convergence in the conclusion via HasSum, and assert all displayed denominators are nonzero; these semantic conditions are our additions, with no change to the formula.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.5.1, p. 257, eq. (11.5.4).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_11_5_1_b (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch (q ^ (n + 1)) q (n + 1) ≠ 0) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 3 * n) * (1 + q ^ (2 * n + 1))) ∧
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-q) (q ^ 2) n * q ^ (n * (n + 3) / 2) / qPoch (q ^ (n + 1)) q (n + 1))
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 3 * n) * (1 + q ^ (2 * n + 1))) := by sorry
end RamanujanLostNotebook.PartI
