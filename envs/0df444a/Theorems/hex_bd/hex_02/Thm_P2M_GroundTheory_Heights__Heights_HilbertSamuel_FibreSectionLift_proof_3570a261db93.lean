-- Prove2me | Theorems.hex_bd.hex_02.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreSectionLift_proof_3570a261db93
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreSectionLift_proof_3570a261db93
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:17:59.495879+00:00
-- url     : https://prove2.me/theorems/bd021ec0-db68-5504-b879-69e6f261e448
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Section Lift proof 3570a261db93: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Section Lift proof 3570a261db93
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Section Lift proof 3570a261db93 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Section Lift proof 3570a261db93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreSectionLift.lean#L13-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreSectionLift.lean#L13-L115

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_67.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsQuotPartGraded
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_87.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreSectionLift
import Theorems.hex_47.hex_58.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_proof_3220265cfd7b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
set_option maxHeartbeats 1000000

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreSectionLift_proof_3570a261db93 (hS : KH.TheoremSStatement) (hG : QuotPartGraded.Statement)
    (hsq : KH.CechDSqStatement) (hdg : KH.CechDDegStatement) (hR : ReductionComplex.Statement)
    (hZ : ZeroCocycleSection.Statement) (hC : SecCochReduce.Statement) : FibreSectionLift.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreSectionLift».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreSectionLift_proof_3570a261db93
