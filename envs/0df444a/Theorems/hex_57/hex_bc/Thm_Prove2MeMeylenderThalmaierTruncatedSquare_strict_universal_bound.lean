-- Prove2me | Theorems.hex_57.hex_bc.Thm_Prove2MeMeylenderThalmaierTruncatedSquare_strict_universal_bound
-- name    : Prove2MeMeylenderThalmaierTruncatedSquare.strict_universal_bound
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:22.269637+00:00
-- url     : https://prove2.me/theorems/57bcd5df-3c02-5739-b82c-88431d52768e
-- title:
--   Every convex body has ratio strictly below one in a genuine cut
-- statement:
--   For 0<a,b<1 and any compact convex planar body with nonempty interior, the square of its source-equivalent covering scale is strictly below twice the product of its area and the truncated square’s area. [Written strict bound](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/meylender-thalmaier-truncated-square/STRICT-BOUND.md) [Original source](https://arxiv.org/pdf/2603.12495v2#page=25) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/meylender-thalmaier-truncated-square/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/meylender-thalmaier-truncated-square/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/meylender-thalmaier-truncated-square/FORMALIZATION.md)
-- source:
--   Balitskiy–Mitrofanov–Polyanskii, §6.2 Conjecture 6.1 and Theorem 3.3, https://arxiv.org/pdf/2603.12495v2#page=25

import Definitions.hex_4e.hex_26.Def_Prove2MeMeylenderThalmaierTruncatedSquare

open Prove2MeMeylenderThalmaierTruncatedSquare

open scoped BigOperators

theorem Prove2MeMeylenderThalmaierTruncatedSquare.strict_universal_bound (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (K : Set Plane) (hK : IsCompact K) (hC : Convex ℝ K) (hI : (interior K).Nonempty) :
    (coverScale a b K)^2 < 2*area K*area (cutSquare a b) := by sorry
