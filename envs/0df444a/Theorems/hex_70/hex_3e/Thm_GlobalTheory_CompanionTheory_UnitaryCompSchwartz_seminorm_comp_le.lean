-- Prove2me | Theorems.hex_70.hex_3e.Thm_GlobalTheory_CompanionTheory_UnitaryCompSchwartz_seminorm_comp_le
-- name    : GlobalTheory.CompanionTheory.UnitaryCompSchwartz.seminorm_comp_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:25.496671+00:00
-- url     : https://prove2.me/theorems/703e4204-1f0d-5586-aee6-de88b843fe3a
-- title:
--   Unitary Comp Schwartz: seminorm comp le
-- statement:
--   The Unitary Comp Schwartz construction uses the seminorm comp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeminormCompUnitaryLe.lean#L55-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeminormCompUnitaryLe.lean#L55-L78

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

theorem GlobalTheory.CompanionTheory.UnitaryCompSchwartz.seminorm_comp_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L L' : E →L[ℝ] E) (hLL : ∀ z, L' (L z) = z) (hL : ‖L‖ ≤ 2) (hL' : ‖L'‖ ≤ 2)
    (f f' : SchwartzMap E ℂ) (hf : ∀ z, f' z = f (L z)) (i j : ℕ) :
    SchwartzMap.seminorm ℝ i j f' ≤ 2 ^ (i + j) * SchwartzMap.seminorm ℝ i j f := by sorry
