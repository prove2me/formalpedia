-- Prove2me | Theorems.hex_a7.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_SliceExhaustion_varInt_tendsto_sliceCut_ffab4ca9fed2
-- name    : P2M_GroundTheory_Heights__Heights_SliceExhaustion_varInt_tendsto_sliceCut_ffab4ca9fed2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:37:23.302218+00:00
-- url     : https://prove2.me/theorems/a77d9696-628a-5347-b64a-d625be541fd4
-- title:
--   P2 M Ground Theory Heights  Heights Slice Exhaustion var Int tendsto slice Cut ffab4ca9fed2: P2 M Ground Theory Heights  Heights Slice Exhaustion var Int tendsto slice Cut ffab4ca9fed2
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Exhaustion var Int tendsto slice Cut ffab4ca9fed2 construction uses the P2 M Ground Theory Heights  Heights Slice Exhaustion var Int tendsto slice Cut ffab4ca9fed2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceExhaustion.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceExhaustion.lean#L16-L30

import Mathlib
import Definitions.hex_49.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceExhaustion
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_7b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceComponents
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLelongError
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_30.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceImmersiveGeneral
import Definitions.hex_5f.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceExhaustion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Filter Topology Matrix ComplexSets
open scoped ContDiff

theorem P2M_GroundTheory_Heights__Heights_SliceExhaustion_varInt_tendsto_sliceCut_ffab4ca9fed2 {n d : ℕ} (h : HermNorm n)
    (I : Ideal (MvPolynomial (Fin n) ℂ)) (ℓ : Fin n → ℂ) (hM : SliceMassFinite.Statement)
    (hI : I.IsPrime) (hℓ : linForm ℓ - 1 ∈ I) (hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) = d)
    (hsm : SmoothNear (zeroSet I) fun x => Real.log (h.dualNorm x)) :
    Tendsto (fun k => varInt I d (sliceCut h k) fun _ x => Real.log (h.dualNorm x)) atTop
      (𝓝 (varInt I d (fun _ => 1) fun _ x => Real.log (h.dualNorm x))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceExhaustion».«varInt_tendsto_sliceCut» := P2M_GroundTheory_Heights__Heights_SliceExhaustion_varInt_tendsto_sliceCut_ffab4ca9fed2
