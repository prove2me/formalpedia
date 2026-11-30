-- Prove2me | Theorems.hex_58.hex_90.Thm_LateralTheory_DivDb_ConjugateIdempotents_count
-- name    : LateralTheory.DivDb.ConjugateIdempotents.count
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:32.0395+00:00
-- url     : https://prove2.me/theorems/589064a3-0240-5eb1-802e-f5c6cf144444
-- title:
--   Conjugate Idempotents: count
-- statement:
--   The Conjugate Idempotents construction uses the count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ConjugateIdempotents.lean#L117-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ConjugateIdempotents.lean#L117-L161

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_05.hex_77.Def_Development_EtaleCohomology_DivisorCycles_ConjugateIdempotents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ConjugateIdempotents
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.ConjugateIdempotents.count (A : Subalgebra C (Mat C N)) [CharZero C] (p q : Fin n → Mat C N) (hp : Sys p) (hq : Sys q)
    (Q : Fin n → Finset (Fin n)) (hQd : ∀ j k, j ∈ Q k ↔ Iso A (q j) (p k))
    (hF1 : ∀ j k, ¬ Iso A (q j) (p k) → q j * p k = 0)
    (hQ : ∀ j k k', j ∈ Q k → j ∈ Q k' → Q k = Q k') (hne : ∀ k, (Q k).Nonempty) (k0 : Fin n) :
    (Finset.univ.filter (fun k => Q k = Q k0)).card = (Q k0).card := by sorry
