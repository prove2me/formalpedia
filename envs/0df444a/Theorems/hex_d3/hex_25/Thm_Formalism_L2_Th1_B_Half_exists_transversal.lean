-- Prove2me | Theorems.hex_d3.hex_25.Thm_Formalism_L2_Th1_B_Half_exists_transversal
-- name    : Formalism.L2.Th1.B.Half.exists_transversal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:42:40.469936+00:00
-- url     : https://prove2.me/theorems/d3258e30-027e-5b99-9dd0-897b527a9bc8
-- title:
--   Half: exists transversal
-- statement:
--   The Half construction uses the exists transversal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/NormXLeOneOfNotInKernel.lean#L17-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/NormXLeOneOfNotInKernel.lean#L17-L51

import Mathlib
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_74.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementJ
import Definitions.hex_01.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NormXLeOneOfNotInKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Half
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW px IntCurve)
open Formalism.L2.Th1.C (wpShift HasSecondLogDeriv)
open Formalism.ELL (InFormalGroupPoints)

theorem Formalism.L2.Th1.B.Half.exists_transversal (M : Submodule ℤ ℂ) (A : Finset ℂ) :
    ∃ Sq : Finset ℂ, Sq ⊆ A ∧
      (∀ Q ∈ Sq, ∀ Q' ∈ Sq, (Q - Q' ∈ M ∨ Q + Q' ∈ M) → Q = Q') ∧
      (∀ c ∈ A, ∃ Q ∈ Sq, c - Q ∈ M ∨ c + Q ∈ M) := by sorry
