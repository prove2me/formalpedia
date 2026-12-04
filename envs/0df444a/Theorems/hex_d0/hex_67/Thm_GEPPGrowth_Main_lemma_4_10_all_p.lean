-- Prove2me | Theorems.hex_d0.hex_67.Thm_GEPPGrowth_Main_lemma_4_10_all_p
-- name    : GEPPGrowth.Main.lemma_4_10_all_p
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T15:22:42.854486+00:00
-- url     : https://prove2.me/theorems/d0679625-08d5-584a-8afa-45e3a5936ecb
-- title:
--   Lemma 4.10 including p = 0 — Wishart determinant law
-- statement:
--   This is Lemma 4.10 of the paper with the degenerate case $p=0$ included. It was noted by domodus, who proved the original statement, that the hypothesis $p>0$ is not needed.
--
--   Let $n\ge p\ge0$ be integers. For $X\sim W_p(I_p,n)$ (the Wishart law with $n$ degrees of freedom and identity scale),
--
--   $$
--   \det(X)\overset{d}{=}\prod_{i=0}^{p-1}x_i ,
--   $$
--
--   where the $x_i\sim\chi^2_{n-i}$ are independent. For $p=0$ both sides are the point mass at $1$ (empty determinant and empty product).
--
--   This is the determinant distribution used for real Gaussian Gram matrices.
--
--   Differences from the source:
--   - encoding: equality in distribution with independent chi-square factors → equality of determinant pushforward measure and the product-law pushforward; reason: records joint independence and degrees n-i exactly
--   - strengthening: the hypothesis $p>0$ is dropped; reason: the published proof of the original statement does not use it
-- source:
--   Daniel Spielman, Xifan Yu, STOC 2027 submission #1176 (October 2026), Lemma 4.10, printed p.9, PDF p.10 (variant without the hypothesis p > 0)

import Definitions.hex_33.hex_eb.Def_GEPPGrowth_Main_Process
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix
noncomputable section

namespace GEPPGrowth.Main

/-- Lemma 4.10, printed p.9 / PDF p.10. Product measure records joint independence, not only the individual chi-square marginals. Variant without the hypothesis `0 < p`. -/
theorem lemma_4_10_all_p (p n : ℕ) (hpn : p ≤ n) :
    (wishart (1 : Mat p) n).map Matrix.det =
      (Measure.pi (fun i : Fin p => chiSquare (n-i.val))).map (fun x => ∏ i, x i) := by sorry

end GEPPGrowth.Main
