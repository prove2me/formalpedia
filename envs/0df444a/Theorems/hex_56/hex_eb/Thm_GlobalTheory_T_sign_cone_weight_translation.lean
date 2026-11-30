-- Prove2me | Theorems.hex_56.hex_eb.Thm_GlobalTheory_T_sign_cone_weight_translation
-- name    : GlobalTheory.T.sign_cone_weight_translation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:08:36.152263+00:00
-- url     : https://prove2.me/theorems/56eba910-81f8-544e-b2db-9f6d4eef6b1b
-- title:
--   T: sign cone weight translation
-- statement:
--   The T construction uses the sign cone weight translation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightTranslationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightTranslationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e3.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightTranslation
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_a8.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightTranslationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sign_cone_weight_translation : ∀ m : ℕ, (∀ y : (Fin m → SignType) → ℝ, Measurable (gam y)) ∧ (∀ (y : (Fin m → SignType) → ℝ) a b, gam (fun e => y e + sdot e b) (a + b) = gam y a) ∧ ∀ (y y' : (Fin m → SignType) → ℝ) e s t a, (∀ e', SLe e e' ∨ SLe e' e → y e' = y' e') → gam (Function.update y e s) a - gam (Function.update y e t) a = gam (Function.update y' e s) a - gam (Function.update y' e t) a := by sorry
