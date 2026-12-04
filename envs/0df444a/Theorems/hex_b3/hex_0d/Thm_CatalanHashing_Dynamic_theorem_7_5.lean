-- Prove2me | Theorems.hex_b3.hex_0d.Thm_CatalanHashing_Dynamic_theorem_7_5
-- name    : CatalanHashing.Dynamic.theorem_7_5
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T17:11:37.91709+00:00
-- url     : https://prove2.me/theorems/b30d96eb-b5ea-5228-8b35-51517d6cd67c
-- title:
--   Theorem 7.5 — Fair-sojourn Catalan hashing (expected scan costs and maximum stretch)
-- statement:
--   Let $S$ be a static set of $n$ items with positive integer word lengths in an $m$-cell table. Suppose $0<\varepsilon<1$ and $\sum_{x\in S}|x|\le (1-\varepsilon)m$. Draw the resident hashes independently and uniformly. FSCH assigns placement priority by departure order in the virtual processor-sharing schedule and uses the five-bit Catalan metadata representation.
--
--   Write $L_x$ for the number of cells scanned when querying resident item $x$. Each fixed item satisfies $\mathbb{E}[L_x]\le 1+|x|/\varepsilon$. An absent key with an independent uniform hash has expected scan cost at most $2+1/\varepsilon$.
--
--   FSCH also controls the worst stretch across all residents of one realized table. Averaging that maximum over the hashes gives
--   $$\mathbb{E}\!\left[\max_{x\in S}\frac{L_x}{|x|}\right]\le 1+\frac{\ln n+1}{\varepsilon}.$$
--   All costs under this maximum use the same resident hashes. In Lean the finite supremum takes value zero for an empty item set.
-- source:
--   Alex Conway, Hanna Komlós, William Kuszmaul. Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, §§7.3–7.4, pp. 28–30, especially Theorem 7.5 on p. 29. https://arxiv.org/html/2611.05235v1#S7.SS4

import Definitions.hex_eb.hex_6c.Def_CatalanHashing_Dynamic_FairSojourn

open MeasureTheory
open scoped ENNReal

namespace CatalanHashing.Dynamic

/-- Theorem 7.5. Expected positive and negative scan costs and expected maximum
stretch for one static fair-sojourn Catalan hash table under independent uniform hashes. -/
theorem theorem_7_5 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (m : ℕ) [NeZero m]
    {ι : Type*} [Fintype ι] (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x)
    (hload : (∑ x, (len x : ℝ)) ≤ (1 - ε) * m) :
    Fintype.card CellMeta ≤ 2 ^ 5 ∧
    (∀ x : ι, (∫⁻ h : ι → unitInterval,
        (FairSojourn.scanCost m len h (some x) (h x) : ℝ≥0∞)
        ∂(Measure.pi fun _ => volume)) ≤ ENNReal.ofReal (1 + (len x : ℝ) / ε)) ∧
    ((∫⁻ p : (ι → unitInterval) × unitInterval,
        (FairSojourn.scanCost m len p.1 none p.2 : ℝ≥0∞)
        ∂((Measure.pi fun _ => volume).prod volume)) ≤ ENNReal.ofReal (2 + 1 / ε)) ∧
    (∫⁻ h : ι → unitInterval,
        (Finset.univ : Finset ι).sup (fun x =>
          (FairSojourn.scanCost m len h (some x) (h x) : ℝ≥0∞) / (len x : ℝ≥0∞))
        ∂(Measure.pi fun _ => volume)) ≤
      ENNReal.ofReal (1 + (Real.log (Fintype.card ι : ℝ) + 1) / ε) := by sorry

end CatalanHashing.Dynamic
