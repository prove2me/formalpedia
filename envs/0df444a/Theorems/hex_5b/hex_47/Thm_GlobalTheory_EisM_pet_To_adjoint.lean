-- Prove2me | Theorems.hex_5b.hex_47.Thm_GlobalTheory_EisM_pet_To_adjoint
-- name    : GlobalTheory.EisM.pet_To_adjoint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:28:14.584625+00:00
-- url     : https://prove2.me/theorems/5b47b32e-7ebb-42c8-b391-481cdb901f60
-- title:
--   Eis M: pet To adjoint
-- statement:
--   The Eis M construction uses the pet To adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HalfPeterssonIntegralHeckeTAdjoint.lean#L34-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HalfPeterssonIntegralHeckeTAdjoint.lean#L34-L82

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_b8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeTOperatorQExpansionSlashSumStatement
import Definitions.hex_53.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonDoubleCosetAdjointStatement
import Definitions.hex_06.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrablePeterssonIntegrandModerateGrowthStatement
import Definitions.hex_99.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasModerateGrowthQExpansionOfCoeffPolynomialGrowStatement
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasModerateGrowthAlgebraSlashStableStatement
import Definitions.hex_bc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetPropertiesStatement
import Definitions.hex_0a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuousStatement
import Definitions.hex_65.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftGamma0CosetDecompositionHeckeRepTOperatorStatement
import Definitions.hex_f5.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightGamma0CosetDecompositionAdjugateHeckeTStatement
import Definitions.hex_71.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralHeckeTAdjoint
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

theorem GlobalTheory.EisM.pet_To_adjoint : ∀ (k L N q : ℕ) (ε : DirichletCharacter ℂ N) (ρ : ℍ → ℝ) (h a : ℕ → ℂ), 1 ≤ k → 0 < L → N ∣ L → q.Prime → ¬ q ∣ L → Wt L ρ → CF k L (ch ε) h → MF k L (ch ε) a → pet k ρ (qs h) (qs (To k (ch ε q) q a)) = ch ε q * pet k ρ (qs (To k (ch ε q) q h)) (qs a) := by sorry
