-- Prove2me | Theorems.hex_9b.hex_e9.Thm_GlobalTheory_SplitField_mulVec_mem_of_mem_span
-- name    : GlobalTheory.SplitField.mulVec_mem_of_mem_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:56:28.909536+00:00
-- url     : https://prove2.me/theorems/9be94615-45e5-5e03-b41f-ef9f90ae8e1e
-- title:
--   Split Field: mul Vec mem of mem span
-- statement:
--   The Split Field construction uses the mul Vec mem of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapMulVecMemOfMemSpan.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapMulVecMemOfMemSpan.lean#L58-L66

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.SplitField

theorem GlobalTheory.SplitField.mulVec_mem_of_mem_span {Γ L : Type} [Group Γ] [Field L] {a : ℕ} (τ : Γ →* GL (Fin a) L)
    (W : Submodule L (Fin a → L)) (hW : IsInv τ W) {X : Matrix (Fin a) (Fin a) L}
    (hX : X ∈ Submodule.span L (Set.range fun g => ((τ g : GL (Fin a) L) : Matrix (Fin a) (Fin a) L))) :
    ∀ w ∈ W, X.mulVec w ∈ W := by sorry
