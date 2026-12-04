-- Prove2me | Theorems.hex_96.hex_85.Thm_GlobalTheory_AdaptedExists_gram_eq_zero
-- name    : GlobalTheory.AdaptedExists.gram_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:20:43.756152+00:00
-- url     : https://prove2.me/theorems/9685ca63-455b-55bb-a231-4b62e2f53400
-- title:
--   Adapted Exists: gram eq zero
-- statement:
--   The Adapted Exists construction uses the gram eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasSignatureComplement.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasSignatureComplement.lean#L30-L36

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.AutInhab
open GlobalTheory GlobalTheory.AdaptedExists
variable {E : Type} [Field E] [StarRing E] {n : ℕ}

theorem GlobalTheory.AdaptedExists.gram_eq_zero {k l : Type} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]
    (J : Matrix (Fin n) (Fin n) E) (A : Matrix (Fin n) k E) (B : Matrix (Fin n) l E)
    (h : ∀ x y, star (A *ᵥ x) ⬝ᵥ (J *ᵥ (B *ᵥ y)) = 0) : Aᴴ * J * B = 0 := by sorry
