-- Prove2me | Theorems.hex_d4.hex_a6.Thm_GlobalTheory_SUVol_LieMeas_toFrame_apply
-- name    : GlobalTheory.SUVol.LieMeas.toFrame_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:16:00.148802+00:00
-- url     : https://prove2.me/theorems/d4a6ac40-75a1-43db-91dd-d4ede3154bd3
-- title:
--   Lie Meas: to Frame apply
-- statement:
--   The Lie Meas construction uses the to Frame apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianVolumeLieBasis.lean#L163-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianVolumeLieBasis.lean#L163-L164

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
omit [NumberField E] [IsCMField E]

theorem GlobalTheory.SUVol.LieMeas.toFrame_apply {Ψ : Finset (E →+* ℂ)} (x : Frame Ψ r) (X : Ψ → Fin r → Fin r → ℂ) (τ : Ψ) :
    Matrix.of (fun a b => toFrame x X (τ, a, b)) = (mat x τ)⁻¹ * Matrix.of (X τ) * mat x τ := by sorry
