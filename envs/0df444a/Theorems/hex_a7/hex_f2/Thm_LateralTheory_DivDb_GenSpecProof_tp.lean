-- Prove2me | Theorems.hex_a7.hex_f2.Thm_LateralTheory_DivDb_GenSpecProof_tp
-- name    : LateralTheory.DivDb.GenSpecProof.tp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:59.261174+00:00
-- url     : https://prove2.me/theorems/a7f2e102-179e-5b29-a2bc-55871828f73d
-- title:
--   Gen Spec Proof: tp
-- statement:
--   The Gen Spec Proof construction uses the tp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GenSpecProof.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GenSpecProof.lean#L52-L57

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ab.hex_d1.Def_Development_EtaleCohomology_DivisorCycles_GenSpecProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GenSpecProof
open LateralTheory.DivDb Finset
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.GenSpecProof.tp {p : Fin n → Mat C N} (hp : Sys p) (τ : Fin n → C) (k : Fin n) :
    (∑ j, τ j • p j) * p k = τ k • p k := by sorry
