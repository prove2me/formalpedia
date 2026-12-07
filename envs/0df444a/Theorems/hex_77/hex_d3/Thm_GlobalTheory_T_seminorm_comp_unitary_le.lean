-- Prove2me | Theorems.hex_77.hex_d3.Thm_GlobalTheory_T_seminorm_comp_unitary_le
-- name    : GlobalTheory.T.seminorm_comp_unitary_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:50:36.371904+00:00
-- url     : https://prove2.me/theorems/77d386b5-be0a-5637-ac49-fbade8456512
-- title:
--   T: seminorm comp unitary le
-- statement:
--   The T construction uses the seminorm comp unitary le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeminormCompUnitaryLeStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeminormCompUnitaryLeStatement.lean#L9-L12

import Mathlib
import Definitions.hex_df.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLe
import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_18.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLeStatement
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.seminorm_comp_unitary_le : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : Matrix (Fin 2) (Fin 2) ℂ, κ * κᴴ = 1 →
    ∀ f : SchwartzMap (Fin 2 → ℂ) ℂ, ∃ f' : SchwartzMap (Fin 2 → ℂ) ℂ,
      (∀ v, f' v = f (Matrix.vecMul v κ)) ∧ pS N f' ≤ C * pS N f := by sorry
