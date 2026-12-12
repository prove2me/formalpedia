-- Prove2me | Theorems.hex_61.hex_ce.Thm_HKOT23_FiniteSampler_seed_selected_local_gate
-- name    : HKOT23.FiniteSampler.seed_selected_local_gate
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:25:08.32748+00:00
-- url     : https://prove2.me/theorems/61ce6929-5ad2-5ecb-aaf9-196a6e0652ac
-- title:
--   Clean compute-control-uncompute for a seed-selected local gate
-- statement:
--   Compute the seed equality flag, apply the controlled local unitary, and uncompute the flag. This proves the exact basis-state action on the clean subspace.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open Matrix QAlgorithms QuantumLTF.Membership
open Thm49Primitives Thm410Router QuantumLTF.Membership.Supplement

open Classical in
theorem HKOT23.FiniteSampler.seed_selected_local_gate {h q N K : ℕ} (pat : Qubits h)
    (E : Fin (h+1+h) ↪ Fin N) (f : Fin (q+1) ↪ Fin N)
    (hf : f (Fin.last q) = E ((Fin.last h).castAdd h))
    (hDisj : ∀ i : Fin q, f i.castSucc ∉ Set.range E)
    (U : Matrix (Qubits q) (Qubits q) ℂ)
    (G : Circuit gates12 (q+1)) (hSize : G.size ≤ K)
    (hG : ∀ x y, G.unitary x y =
      if x (Fin.last q) = y (Fin.last q) then
        if x (Fin.last q) then U (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
        else (1 : Matrix (Qubits q) (Qubits q) ℂ) (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
      else 0) :
    ∃ C : Circuit gates12 N, C.size ≤ K+24*(h+1) ∧
      ∀ z : Qubits N, (∀ a : Fin h, z (E (Fin.natAdd (h+1) a))=false) →
        z (f (Fin.last q))=false →
        let seed := fun j : Fin h => z (E (j.castSucc.castAdd h))
        let target : Fin q ↪ Fin N := ⟨fun i => f i.castSucc,
          fun _ _ H => Fin.castSucc_injective _ (f.injective H)⟩
        act C.unitary (ket z) =
          ∑ y : Qubits q, (if seed=pat then U y (z ∘ target)
            else (1 : Matrix (Qubits q) (Qubits q) ℂ) y (z ∘ target)) •
              ket (updateOn target z y) := by sorry
