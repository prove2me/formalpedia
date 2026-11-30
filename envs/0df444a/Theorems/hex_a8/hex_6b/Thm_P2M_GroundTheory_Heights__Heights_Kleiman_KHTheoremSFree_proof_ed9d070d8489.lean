-- Prove2me | Theorems.hex_a8.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_proof_ed9d070d8489
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_proof_ed9d070d8489
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:18:06.296416+00:00
-- url     : https://prove2.me/theorems/a86b7779-0838-5859-97c8-837c3a031fa0
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem SFree proof ed9d070d8489: P2 M Ground Theory Heights  Heights Kleiman KHTheorem SFree proof ed9d070d8489
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem SFree proof ed9d070d8489 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem SFree proof ed9d070d8489 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSFree.lean#L217-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSFree.lean#L217-L223

import Mathlib
import Definitions.hex_27.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeEmbedSt
import Definitions.hex_81.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeDecompSt
import Definitions.hex_95.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeIndepSt
import Definitions.hex_4e.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombContractSt
import Definitions.hex_78.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombCyclicSt
import Definitions.hex_08.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeBadFiniteSt
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_d8.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSFree
import Theorems.hex_d4.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1GenerationDevissage_proof_680543fabc4b
import Theorems.hex_c6.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_proof_a93c73148448
import Theorems.hex_97.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_proof_5074117096db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KHFree
noncomputable section
set_option linter.unusedSectionVars false

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_proof_ed9d070d8489 (hE : KHFreeEmbed.Statement) (hD : KHFreeDecomp.Statement) (hI : KHFreeIndep.Statement)
    (hC : KHCombContract.Statement) (hY : KHCombCyclic.Statement) (hF : KHFreeBadFinite.Statement) :
    KH.TheoremSFreeStatement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremSFree».«proof» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_proof_ed9d070d8489
