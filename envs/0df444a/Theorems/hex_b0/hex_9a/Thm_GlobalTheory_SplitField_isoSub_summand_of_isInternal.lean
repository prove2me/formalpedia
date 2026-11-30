-- Prove2me | Theorems.hex_b0.hex_9a.Thm_GlobalTheory_SplitField_isoSub_summand_of_isInternal
-- name    : GlobalTheory.SplitField.isoSub_summand_of_isInternal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:57:59.405801+00:00
-- url     : https://prove2.me/theorems/b09acdd4-fad0-5b55-aac8-603b78d2e01f
-- title:
--   Split Field: iso Sub summand of is Internal
-- statement:
--   The Split Field construction uses the iso Sub summand of is Internal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IrreducibleSubrepIsoSummandOfIsInternal.lean#L7-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IrreducibleSubrepIsoSummandOfIsInternal.lean#L7-L108

import Mathlib
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
import Definitions.hex_4a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSubrepIsoSummandOfIsInternal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.SplitField
open GlobalTheory GlobalTheory.SplitField

theorem GlobalTheory.SplitField.isoSub_summand_of_isInternal {Γ L : Type} [Group Γ] [Field L] {a n : ℕ}
    (τ : Γ →* GL (Fin a) L) (Us : Fin n → Submodule L (Fin a → L)) (hI : DirectSum.IsInternal Us)
    (hU : ∀ m, IsIrrSub τ (Us m)) (W : Submodule L (Fin a → L)) (hW : IsIrrSub τ W) :
    ∃ m, IsoSub τ W (Us m) := by sorry
