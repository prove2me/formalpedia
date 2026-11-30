-- Prove2me | Theorems.hex_b1.hex_e8.Thm_GlobalTheory_SemisimpleDecomp_exists_irr_le
-- name    : GlobalTheory.SemisimpleDecomp.exists_irr_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:02:26.184706+00:00
-- url     : https://prove2.me/theorems/b1e8fee2-1498-54e4-a0b2-38c6023ea14f
-- title:
--   Semisimple Decomp: exists irr le
-- statement:
--   The Semisimple Decomp construction uses the exists irr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleMatrixRepIsInternalIrreducible.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleMatrixRepIsInternalIrreducible.lean#L15-L24

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleMatrixRepIsInternalIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.SemisimpleDecomp
variable {k Γ : Type} [Field k] [Group Γ] {a : ℕ}

theorem GlobalTheory.SemisimpleDecomp.exists_irr_le {ρ : Γ →* GL (Fin a) k} {U : Submodule k (Fin a → k)} (hU : IsInv ρ U)
    (h0 : U ≠ ⊥) : ∃ W, W ≤ U ∧ IsIrrSub ρ W := by sorry
