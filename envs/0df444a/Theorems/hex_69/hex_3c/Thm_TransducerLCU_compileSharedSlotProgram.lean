-- Prove2me | Theorems.hex_69.hex_3c.Thm_TransducerLCU_compileSharedSlotProgram
-- name    : TransducerLCU.compileSharedSlotProgram
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-12T18:55:22.637387+00:00
-- url     : https://prove2.me/theorems/693ca085-540d-5020-b634-cd0bff7626b5
-- title:
--   Coherent compilation of a public shared-slot routing schedule
-- statement:
--   Consider a finite branch register, a fixed seed in the slot register, and an $L$-round public schedule. In each round and branch the schedule specifies a slot of the shared select oracle or an idle step. Public, branch-dependent unitaries act before the first round and after every round. A fixed sequence of gates and exactly $L$ controlled select calls preserves the branch and slot labels. On the seed slot and each branch its action is exactly the prescribed product of gates and routed slots, with identity on idle rounds. Every other slot also has a unitary action within its branch. The construction permits query bounds for exact LCU when the input branches have differing lengths.
-- source:
--   Auxiliary compilation lemma for https://arxiv.org/abs/2609.40073v1, Assumption 2.1, p. 10.

import Mathlib
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess

open Matrix TransducerLCU

theorem TransducerLCU.compileSharedSlotProgram
    (W Ix B : Type) [Fintype W] [DecidableEq W] [Fintype Ix] [DecidableEq Ix]
    [Fintype B] [DecidableEq B] (r L : ℕ) (D : SharedCircuits W Ix r)
    (seed : D.SelIdx) (route : Fin L → B → Option D.SelIdx)
    (G : Fin (L + 1) → B → Matrix W W ℂ)
    (hG : ∀ k b, G k b ∈ Matrix.unitaryGroup W ℂ) :
    ∃ steps : List (Step Unit (fun _ => D.SelIdx × W) (W × (D.SelIdx × B))),
      steps.countP OracleCircuit.Step.isCall = L ∧
      ∀ P : Fin r → Matrix W W ℂ,
        (∀ i, P i ∈ Matrix.unitaryGroup W ℂ) →
        ∃ M : D.SelIdx × B → Matrix W W ℂ,
          (∀ s, M s ∈ Matrix.unitaryGroup W ℂ) ∧
          steps.foldl (fun acc step =>
            OracleCircuit.stepMatrix (fun _ => D.selQ P) step * acc) 1 =
              Matrix.blockDiagonal M ∧
          ∀ b, M (seed, b) =
            circuitProd (fun k => G k b) (fun k =>
              match route k b with
              | none => 1
              | some s => D.Q P s.1 s.2) := by sorry
