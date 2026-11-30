-- Prove2me | Theorems.hex_79.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassLimit_varInt_one_fsLogReg_45f0d9f2e9cd
-- name    : P2M_GroundTheory_Heights__Heights_SliceRegMassLimit_varInt_one_fsLogReg_45f0d9f2e9cd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:45.05481+00:00
-- url     : https://prove2.me/theorems/79f535de-e77e-52e7-9ca0-d0e6a0a09783
-- title:
--   P2 M Ground Theory Heights  Heights Slice Reg Mass Limit var Int one fs Log Reg 45f0d9f2e9cd: P2 M Ground Theory Heights  Heights Slice Reg Mass Limit var Int one fs Log Reg 45f0d9f2e9cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Reg Mass Limit var Int one fs Log Reg 45f0d9f2e9cd construction uses the P2 M Ground Theory Heights  Heights Slice Reg Mass Limit var Int one fs Log Reg 45f0d9f2e9cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegMassLimit.lean#L61-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegMassLimit.lean#L61-L90

import Mathlib
import Definitions.hex_5a.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegMassLimit
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_86.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormLelongCompact
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_9d.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_3f.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceComponents
import Definitions.hex_8f.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarIntAdd
import Definitions.hex_d8.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSymm
import Definitions.hex_45.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLelongRegularise
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_61.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegMassLimit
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceRegMassLimit

theorem P2M_GroundTheory_Heights__Heights_SliceRegMassLimit_varInt_one_fsLogReg_45f0d9f2e9cd (hC : SliceCutOffLimit.Statement) (hS : StokesOnVariety.Statement) {n e : ℕ}
    (h : HermNorm n) (W : Ideal (MvPolynomial (Fin n) ℂ)) (F : MvPolynomial (Fin (e + 2) × Fin n) ℂ)
    (u' ℓ : Fin n → ℂ) {ε : ℝ} (hW : IsProjPrime W) (hF : IsChowForm W (e + 2) F) (hℓ : linForm ℓ ∉ W)
    (hε : 0 < ε) :
    varInt (W ⊔ Ideal.span {linForm ℓ - 1}) (e + 1) (fun _ => 1)
      (vecCons (fsLogReg h u' ε) fun _ x => Real.log (h.dualNorm x)) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceRegMassLimit».«varInt_one_fsLogReg» := P2M_GroundTheory_Heights__Heights_SliceRegMassLimit_varInt_one_fsLogReg_45f0d9f2e9cd
