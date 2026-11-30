-- Prove2me | Theorems.hex_98.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_SliceFormLelong_tendsto_varietyIntegral_sliceCutoff_mul_224913380750
-- name    : P2M_GroundTheory_Heights__Heights_SliceFormLelong_tendsto_varietyIntegral_sliceCutoff_mul_224913380750
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:39:32.54529+00:00
-- url     : https://prove2.me/theorems/98ebbe52-6073-4415-a71a-63ea89e69fdc
-- title:
--   P2 M Ground Theory Heights  Heights Slice Form Lelong tendsto variety Integral slice Cutoff mul 224913380750: P2 M Ground Theory Heights  Heights Slice Form Lelong tendsto variety Integral slice Cutof
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Form Lelong tendsto variety Integral slice Cutoff mul 224913380750 construction uses the P2 M Ground Theory Heights  Heights Slice Form Lelong tendsto variety Integral slice Cutoff mul 224913380750 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceFormLelong.lean#L24-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceFormLelong.lean#L24-L41

import Mathlib
import Definitions.hex_e8.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormLelong
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_7b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceComponents
import Definitions.hex_86.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormLelongCompact
import Definitions.hex_01.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegTail
import Definitions.hex_ba.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceWeightMassFinite
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_30.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceImmersiveGeneral
import Definitions.hex_c5.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_SliceCut
import Definitions.hex_a9.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceFormLelong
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

theorem P2M_GroundTheory_Heights__Heights_SliceFormLelong_tendsto_varietyIntegral_sliceCutoff_mul_224913380750 {n d : ℕ} (h : HermNorm n)
    (I : Ideal (MvPolynomial (Fin n) ℂ)) (ℓ : Fin n → ℂ) (a : (Fin n → ℂ) → ℝ)
    (hM : SliceWeightMassFinite.Statement) (hI : I.IsPrime) (hℓ : linForm ℓ - 1 ∈ I)
    (hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) = d)
    (ha : ∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → a (t • x) = a x) (hac : ContinuousOn a {x | x ≠ 0}) :
    Tendsto (fun k => varInt I d (fun x => sliceCut h k x * a x) fun _ x => Real.log (h.dualNorm x))
      atTop (𝓝 (varInt I d a fun _ x => Real.log (h.dualNorm x))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceFormLelong».«tendsto_varietyIntegral_sliceCutoff_mul» := P2M_GroundTheory_Heights__Heights_SliceFormLelong_tendsto_varietyIntegral_sliceCutoff_mul_224913380750
