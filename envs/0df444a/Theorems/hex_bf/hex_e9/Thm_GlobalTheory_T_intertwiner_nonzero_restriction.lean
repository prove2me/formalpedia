-- Prove2me | Theorems.hex_bf.hex_e9.Thm_GlobalTheory_T_intertwiner_nonzero_restriction
-- name    : GlobalTheory.T.intertwiner_nonzero_restriction
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:28:53.3322+00:00
-- url     : https://prove2.me/theorems/bfe99cc0-8f85-431b-bd83-0b3ee5d957d0
-- title:
--   T: intertwiner nonzero restriction
-- statement:
--   The T construction uses the intertwiner nonzero restriction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerNonzeroRestrictionStatement.lean#L5-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerNonzeroRestrictionStatement.lean#L5-L11

import Mathlib
import Definitions.hex_c9.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerNonzeroRestriction
import Mathlib
import Definitions.hex_0b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerNonzeroRestrictionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.intertwiner_nonzero_restriction : ∀ {H V U Y : Type} [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ H V) (σ : Representation ℂ H U)
    (θ : Representation ℂ H Y) {ι : Type} [Fintype ι] (E : ι → ρ.IntertwiningMap σ)
    (R S : Subrepresentation ρ) (φ : S.toRepresentation.IntertwiningMap θ) (s : S.toSubmodule),
    (s : V) ∈ R.toSubmodule → φ s ≠ 0 → (∀ v ∈ R.toSubmodule, (∀ i, E i v = 0) → v = 0) →
    ∃ (S' : Subrepresentation σ) (φ' : S'.toRepresentation.IntertwiningMap θ), φ' ≠ 0 := by sorry
