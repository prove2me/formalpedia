-- Prove2me | Theorems.hex_8d.hex_32.Thm_LateralTheory_DivDb_GenSpecProof_eig
-- name    : LateralTheory.DivDb.GenSpecProof.eig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:50:07.179326+00:00
-- url     : https://prove2.me/theorems/8d32bc94-e721-5729-a822-1e5669cfb728
-- title:
--   Gen Spec Proof: eig
-- statement:
--   The Gen Spec Proof construction uses the eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GenSpecProof.lean#L102-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GenSpecProof.lean#L102-L136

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

theorem LateralTheory.DivDb.GenSpecProof.eig {p : Fin n → Mat C N} {x : Mat C N} {π : Equiv.Perm (Fin n)} (hp : Sys p)
    (hxu : IsUnit x) (hx : ∀ j, x * p j = p (π j) * x) (τ : Fin n → C) (hτ : ∀ j, τ j ≠ 0)
    (i : Fin n) (l : C) (v : Fin N → C) (hv : v ≠ 0) (hy : (x * ∑ j, τ j • p j) *ᵥ v = l • v)
    (hs : ∀ k, ¬ π.SameCycle i k → p k *ᵥ v = 0) :
    ∃ β : C, β ≠ 0 ∧ (x ^ (univ.filter (fun m => π.SameCycle i m)).card).charpoly.IsRoot β ∧
      l ^ (univ.filter (fun m => π.SameCycle i m)).card =
        (∏ k ∈ univ.filter (fun m => π.SameCycle i m), τ k) * β := by sorry
