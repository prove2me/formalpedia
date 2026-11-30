-- Prove2me | Theorems.hex_99.hex_e2.Thm_Formalism_L2_FormalSeriesBounds_RF_WeightHomogeneousLetters_isWH_aeval
-- name    : Formalism.L2.FormalSeriesBounds.RF.WeightHomogeneousLetters.isWH_aeval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T01:10:42.70512+00:00
-- url     : https://prove2.me/theorems/99e2773d-29a7-4c05-a0f9-588ecfde9c75
-- title:
--   Weight Homogeneous Letters: is WH aeval
-- statement:
--   The Weight Homogeneous Letters construction uses the is WH aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IsWHLetterMinorK.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IsWHLetterMinorK.lean#L21-L34

import Definitions.hex_f9.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCInv
import Definitions.hex_1c.hex_63.Def_Formalism_LocalToGlobal_CharacterGerms_NormOneRowDegrees
import Definitions.hex_6a.hex_3d.Def_Formalism_LocalToGlobal_CharacterGerms_IsWHLetterMinorK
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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.RF
open Formalism.IncomingBounds Formalism.L2.Pj MvPolynomial
open Formalism.L2.FormalSeriesBounds.RF.WeightHomogeneousLetters
open WeightHomogeneousMinors
variable {R : Type} [CommRing R]

theorem Formalism.L2.FormalSeriesBounds.RF.WeightHomogeneousLetters.isWH_aeval {σ τ : Type} {w : τ → ℕ} {w' : σ → ℕ} (f : σ → MvPolynomial τ R)
    (hf : ∀ x, IsWeightedHomogeneous w (f x) (w' x)) {p : MvPolynomial σ R} {D : ℕ}
    (hp : IsWeightedHomogeneous w' p D) : IsWeightedHomogeneous w (aeval f p) D := by sorry
