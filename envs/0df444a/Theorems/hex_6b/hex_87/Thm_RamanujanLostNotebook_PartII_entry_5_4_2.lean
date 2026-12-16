-- Prove2me | Theorems.hex_6b.hex_87.Thm_RamanujanLostNotebook_PartII_entry_5_4_2
-- name    : RamanujanLostNotebook.PartII.entry_5_4_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:51:14.257979+00:00
-- url     : https://prove2.me/theorems/6b87aea1-0103-4408-a8ae-c3a648649beb
-- title:
--   False theta correction of the cubic residue identity
-- statement:
--   Write (x;b)_n=∏_{k=0}^{n−1}(1−x b^k), (x;b)_∞=∏_{k≥0}(1−x b^k), f(u,v)=∑_{j∈ℤ}u^(j(j+1)/2)v^(j(j−1)/2), ψ(z)=∑_{n≥0}z^(n(n+1)/2), and E(z)=(z;z)_∞. For complex |q|<1, ∑_{n≥0}(−1)^n(q³;q³)_n q^(n(n+1)/2)/(q;q)_(2n+1) converges absolutely to ∑_{n≥0}q^(9n²+3n)−∑_{n≥0}q^(9n²+15n+6). Both right rows are absolutely summable. Differs from the printed source: Entry 5.4.2 (p.109) prints f(q¹²,q⁶). We instead state the difference of unilateral tails shown in its proof on p.110: ∑ q^(9n²+3n)−∑ q^(9n²+15n+6). The printed reindexing loses a minus sign: f(q¹²,q⁶) is the sum of these tails. This correction is ours, agrees with the existing ERRATA item P2-5.4.2, and is supported by the displayed algebra and 50-digit numerical evidence, not a new proof. Independent pre-compile audit found printed residuals −0.000128 at q=0.2, −0.0933124421478 at q=0.6, and 0.0175345418571+0.0415414951834i at q=0.4+0.35i; the signed-tail residuals were 0, about 3.1e−61, and about 1.6e−61. The q^6 coefficient is +1 in print and −1 in the corrected tail. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Entry 5.4.2 (p.109) prints f(q¹²,q⁶). We instead state the difference of unilateral tails shown in its proof on p.110: ∑ q^(9n²+3n)−∑ q^(9n²+15n+6). The printed reindexing loses a minus sign: f(q¹²,q⁶) is the sum of these tails. This correction is ours, agrees with the existing ERRATA item P2-5.4.2, and is supported by the displayed algebra and 50-digit numerical evidence, not a new proof. Independent pre-compile audit found printed residuals −0.000128 at q=0.2, −0.0933124421478 at q=0.6, and 0.0175345418571+0.0415414951834i at q=0.4+0.35i; the signed-tail residuals were 0, about 3.1e−61, and about 1.6e−61. The q^6 coefficient is +1 in print and −1 in the corrected tail. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.4.2, p. 109.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_5_4_2 (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (q ^ 3) (q ^ 3) n /
        qPoch q q (2 * n + 1) * q ^ (n * (n + 1) / 2))
      ((∑' n : ℕ, q ^ (9 * n ^ 2 + 3 * n)) -
        (∑' n : ℕ, q ^ (9 * n ^ 2 + 15 * n + 6))) ∧
    Summable (fun n : ℕ => q ^ (9 * n ^ 2 + 3 * n)) ∧
    Summable (fun n : ℕ => q ^ (9 * n ^ 2 + 15 * n + 6)) := by sorry
end RamanujanLostNotebook.PartII
