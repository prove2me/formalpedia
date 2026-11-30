-- Prove2me | Theorems.hex_bb.hex_af.Thm_GlobalTheory_EisM_latF_kills
-- name    : GlobalTheory.EisM.latF_kills
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:26:47.42859+00:00
-- url     : https://prove2.me/theorems/bbaf18df-f544-5d0e-b509-d5245358c684
-- title:
--   Eis M: lat F kills
-- statement:
--   The Eis M construction uses the lat F kills property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankinUnfoldingPeterssonEisensteinLatticeSum.lean#L70-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankinUnfoldingPeterssonEisensteinLatticeSum.lean#L70-L91

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_4f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableCardDivisorsSqDivOneAddRpowStatement
import Definitions.hex_b1.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RegularizedEisensteinLatticeSumEqTsumOfKillsStatement
import Definitions.hex_93.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitStripIntegralQExpansionEqLSeriesStatement
import Definitions.hex_ae.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinMeanSquareCuspFormStatement
import Definitions.hex_5a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinLatticeSumGcdFactorOutStatement
import Definitions.hex_bd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnStripUnfoldedRankinIntegrandStatement
import Definitions.hex_da.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralCoprimeSumUnfoldToUnitStripStatement
import Definitions.hex_0a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuousStatement
import Definitions.hex_ad.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinUnfoldingPeterssonEisensteinLatticeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.latF_kills (L : ℕ) (φ : DirichletCharacter ℂ L) (hφ : φ ≠ 1) :
    Kills L (0, 1) (latF L (fun _ => 1) φ) := by sorry
