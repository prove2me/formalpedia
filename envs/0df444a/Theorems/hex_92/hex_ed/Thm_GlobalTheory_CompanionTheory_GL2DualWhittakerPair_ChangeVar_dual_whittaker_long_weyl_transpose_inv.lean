-- Prove2me | Theorems.hex_92.hex_ed.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_ChangeVar_dual_whittaker_long_weyl_transpose_inv
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar.dual_whittaker_long_weyl_transpose_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:50:47.314075+00:00
-- url     : https://prove2.me/theorems/92ed8fa8-9b62-5414-82f9-a7c8d57dbebd
-- title:
--   Change Var: dual whittaker long weyl transpose inv
-- statement:
--   The Change Var construction uses the dual whittaker long weyl transpose inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualChangeOfVariablesIdentities.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualChangeOfVariablesIdentities.lean#L56-L59

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_01.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationFourthHypothesis
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_7e.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualChangeOfVariablesIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar.dual_whittaker_long_weyl_transpose_inv (W₀ : GL (Fin 2) F → ℂ) (z : GL (Fin 2) F) :
    dW2 W₀ (w2 * tinv z) = W₀ z := by sorry
