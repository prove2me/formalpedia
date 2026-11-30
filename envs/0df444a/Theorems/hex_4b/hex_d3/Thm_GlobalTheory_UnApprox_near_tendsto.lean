-- Prove2me | Theorems.hex_4b.hex_d3.Thm_GlobalTheory_UnApprox_near_tendsto
-- name    : GlobalTheory.UnApprox.near_tendsto
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:11:51.25824+00:00
-- url     : https://prove2.me/theorems/4bd34890-5eec-5df6-857c-f4c1f4616b54
-- title:
--   Un Approx: near tendsto
-- statement:
--   The Un Approx construction uses the near tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/StrongApproximationUnitaryCongruence.lean#L108-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/StrongApproximationUnitaryCongruence.lean#L108-L129

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.UnApprox
open Filter Topology IsDedekindDomain
noncomputable section
variable {K : Type} [Field K] {r : ℕ}
variable [StarRing K]

theorem GlobalTheory.UnApprox.near_tendsto [CharZero K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [T1Space K]
    (G : Matrix (Fin r) (Fin r) K) {A : Matrix (Fin r) (Fin r) K} (hA : (1 + A).det ≠ 0) {e : ℕ → K}
    (h1 : Tendsto e atTop (𝓝 1)) (h0 : Tendsto (fun k => star (e k)) atTop (𝓝 0)) :
    Tendsto (fun k => near G A (e k)) atTop (𝓝 A) := by sorry
