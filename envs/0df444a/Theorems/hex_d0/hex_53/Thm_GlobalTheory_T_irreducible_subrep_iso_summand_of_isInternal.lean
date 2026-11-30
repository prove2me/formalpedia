-- Prove2me | Theorems.hex_d0.hex_53.Thm_GlobalTheory_T_irreducible_subrep_iso_summand_of_isInternal
-- name    : GlobalTheory.T.irreducible_subrep_iso_summand_of_isInternal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:31:05.608615+00:00
-- url     : https://prove2.me/theorems/d0531ddf-04dc-5fd8-a6e0-679f8d9da5aa
-- title:
--   T: irreducible subrep iso summand of is Internal
-- statement:
--   The T construction uses the irreducible subrep iso summand of is Internal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IrreducibleSubrepIsoSummandOfIsInternalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IrreducibleSubrepIsoSummandOfIsInternalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSubrepIsoSummandOfIsInternal
import Mathlib
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
import Definitions.hex_b1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSubrepIsoSummandOfIsInternalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.SplitField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.irreducible_subrep_iso_summand_of_isInternal : ∀ {Γ L : Type} [Group Γ] [Field L] {a n : ℕ} (τ : Γ →* GL (Fin a) L) (Us : Fin n → Submodule L (Fin a → L)), DirectSum.IsInternal Us → (∀ m, IsIrrSub τ (Us m)) → ∀ W, IsIrrSub τ W → ∃ m, IsoSub τ W (Us m) := by sorry
