-- Prove2me | Theorems.hex_cf.hex_7a.Thm_GlobalTheory_SUVol_LieMeas_inner_eq_sum_trace
-- name    : GlobalTheory.SUVol.LieMeas.inner_eq_sum_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:57:48.760351+00:00
-- url     : https://prove2.me/theorems/cf7aba33-6b4c-5d48-9ed7-149bf985184b
-- title:
--   Lie Meas: inner eq sum trace
-- statement:
--   The Lie Meas construction uses the inner eq sum trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianVolumeLieBasis.lean#L185-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianVolumeLieBasis.lean#L185-L188

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_ec.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianVolumeLieBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.LieMeas
open MeasureTheory Matrix
open scoped ENNReal
open NumberField GlobalTheory.SUVol GlobalTheory.SUVol.DensOne ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.SUVol.LieMeas.inner_eq_sum_trace {ι : Type} [Fintype ι] (Y Z : EuclideanSpace ℂ (ι × Fin r × Fin r)) :
    inner ℝ Y Z = ∑ τ, (trace (Matrix.of (fun a b => Y (τ, a, b)) * (Matrix.of (fun a b => Z (τ, a, b)))ᴴ)).re := by sorry
