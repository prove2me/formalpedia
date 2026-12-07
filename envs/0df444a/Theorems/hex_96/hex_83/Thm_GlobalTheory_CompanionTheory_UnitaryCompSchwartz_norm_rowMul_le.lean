-- Prove2me | Theorems.hex_96.hex_83.Thm_GlobalTheory_CompanionTheory_UnitaryCompSchwartz_norm_rowMul_le
-- name    : GlobalTheory.CompanionTheory.UnitaryCompSchwartz.norm_rowMul_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:51.442082+00:00
-- url     : https://prove2.me/theorems/968340ba-d436-5533-a712-9485f1c43876
-- title:
--   Unitary Comp Schwartz: norm row Mul le
-- statement:
--   The Unitary Comp Schwartz construction uses the norm row Mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeminormCompUnitaryLe.lean#L37-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeminormCompUnitaryLe.lean#L37-L53

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_df.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitaryCompSchwartz

theorem GlobalTheory.CompanionTheory.UnitaryCompSchwartz.norm_rowMul_le {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖rowMul A‖ ≤ 2 := by sorry
