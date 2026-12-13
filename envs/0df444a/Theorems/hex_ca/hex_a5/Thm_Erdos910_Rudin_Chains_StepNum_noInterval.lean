-- Prove2me | Theorems.hex_ca.hex_a5.Thm_Erdos910_Rudin_Chains_StepNum_noInterval
-- name    : Erdos910.Rudin.Chains.StepNum.noInterval
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:40.623525+00:00
-- url     : https://prove2.me/theorems/caa51bd2-1e81-517a-8bf5-5c65361100b9
-- title:
--   Vertical intervals shrink by the factor N
-- statement:
--   Stage $n+1$ sits inside stage $n$ through the step map (`stepMap`, `stepOf`): the new strip is folded once and runs as an outgoing lane over the right run and a returning lane back over both runs, with $N \ge 6$ new links in each old link. Let $A$ be a subset of the new strip such that every vertical interval $\{x\} \times [y_1, y_2] \subseteq A$ over a run has $y_2 - y_1 \le \delta$. Then every vertical interval over a run in the image of $A$ under the step map has length at most $\delta / N$.
--
--   _Role:_ shows that $I$ contains no vertical intervals.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L192-L252

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

theorem Erdos910.Rudin.Chains.StepNum.noInterval {A : Set (ℝ × ℝ)} (hA : A ⊆ rect L') {δ : ℝ} (hδ : 0 ≤ δ)
    (hind : ∀ x y₁ y₂, Good L' m' x → (∀ y ∈ Icc y₁ y₂, (x, y) ∈ A) → y₂ - y₁ ≤ δ)
    {x y₁ y₂ : ℝ} (hx : Good L m x) (h : ∀ y ∈ Icc y₁ y₂, (x, y) ∈ stepMap N u k '' A) :
    y₂ - y₁ ≤ δ / N := by sorry
