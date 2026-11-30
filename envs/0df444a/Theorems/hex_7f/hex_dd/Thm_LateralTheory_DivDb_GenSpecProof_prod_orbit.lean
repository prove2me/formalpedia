-- Prove2me | Theorems.hex_7f.hex_dd.Thm_LateralTheory_DivDb_GenSpecProof_prod_orbit
-- name    : LateralTheory.DivDb.GenSpecProof.prod_orbit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:50:00.290127+00:00
-- url     : https://prove2.me/theorems/7fdd6dbc-d019-510e-9d81-186f999d56a7
-- title:
--   Gen Spec Proof: prod orbit
-- statement:
--   The Gen Spec Proof construction uses the prod orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GenSpecProof.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GenSpecProof.lean#L41-L44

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

theorem LateralTheory.DivDb.GenSpecProof.prod_orbit (π : Equiv.Perm (Fin n)) (k : Fin n) (τ : Fin n → C) :
    ∏ s ∈ range (Function.minimalPeriod π k), τ ((π^[s]) k) =
      ∏ m ∈ univ.filter (fun m => π.SameCycle k m), τ m := by sorry
