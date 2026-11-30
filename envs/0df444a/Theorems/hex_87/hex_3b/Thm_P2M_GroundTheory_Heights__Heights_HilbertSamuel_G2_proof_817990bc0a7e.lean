-- Prove2me | Theorems.hex_87.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G2_proof_817990bc0a7e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_G2_proof_817990bc0a7e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:22:25.538931+00:00
-- url     : https://prove2.me/theorems/873bdc17-5dd8-5bc3-9915-533b371297e2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel G2 proof 817990bc0a7e: P2 M Ground Theory Heights  Heights Hilbert Samuel G2 proof 817990bc0a7e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel G2 proof 817990bc0a7e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel G2 proof 817990bc0a7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ZcombIsConjInvariantH.lean#L39-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ZcombIsConjInvariantH.lean#L39-L89

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ef.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaSection
import Definitions.hex_6b.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionProduct
import Definitions.hex_ac.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturbSemipos
import Definitions.hex_9d.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleGeneric
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_49.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZCombLimit
import Definitions.hex_a6.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ZcombIsConjInvariantH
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
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_G2_proof_817990bc0a7e (hK : KodairaSection.Statement) (hS : SectionProduct.Statement)
    (hP : PerturbSemipos.Statement) (hG : NefAmpleGeneric.Statement) (hF : NefAmpleFibre.Statement)
    (hL : ZCombLimit.Statement) : G2.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«G2».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_G2_proof_817990bc0a7e
