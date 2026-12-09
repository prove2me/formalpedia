-- Prove2me | Theorems.hex_be.hex_f3.Thm_QuantumLTF_Membership_Supplement_selected_tensor_three_queries
-- name    : QuantumLTF.Membership.Supplement.selected_tensor_three_queries
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:17:40.656726+00:00
-- url     : https://prove2.me/theorems/bef31bd4-5675-5eaa-b71b-2925f58f049a
-- title:
--   Selection and three example queries with exact product amplitude
-- statement:
--   Apply a selected unitary and three forward oracle calls to disjoint registers. Conditional on the fixed zero wires, the outgoing amplitude is the product of the selected-register amplitude, the dormant amplitude and the three examples.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Theorems.hex_36.hex_71.Thm_QuantumLTF_Membership_Supplement_embedded_tensor_factor_action
import Theorems.hex_f0.hex_ca.Thm_QuantumLTF_Membership_Supplement_clean_three_query_amplitudes
open Matrix QAlgorithms QuantumLTF.Example QuantumLTF.Membership.Supplement Thm410Router

open Classical in
theorem QuantumLTF.Membership.Supplement.selected_tensor_three_queries {a b m n q : ℕ} (e : Fin a ↪ Fin m) (d : Fin b ↪ Fin m)
    (Q : Fin 3 → Fin (n*q+1) ↪ Fin m)
    (hED : ∀ i, d i ∉ Set.range e)
    (hQE : ∀ j i, Q j i ∉ Set.range e) (hQD : ∀ j i, Q j i ∉ Set.range d)
    (hQQ : ∀ j k, j ≠ k → ∀ i, Q j i ∉ Set.range (Q k))
    (V : Matrix (Qubits a) (Qubits a) ℂ)
    (U : Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ)
    (w : EuclideanSpace ℝ (Fin n)) (hw : IsQEX (q:=q) w U)
    (ψ : EuclideanSpace ℂ (Qubits a)) (α : Qubits b → ℂ) :
    let clean (y : Qubits m) := ∀ i, i ∉ Set.range e → i ∉ Set.range d → y i = false
    let cleanQ (y : Qubits m) := ∀ i, i ∉ Set.range e → i ∉ Set.range d →
      (∀ j, i ∉ Set.range (Q j)) → y i = false
    let input : EuclideanSpace ℂ (Qubits m) := WithLp.toLp 2 fun y =>
      if clean y then ψ (y ∘ e)*α (y ∘ d) else 0
    ∀ y, act (embedOp U (Q 2)*embedOp U (Q 1)*embedOp U (Q 0)*embedOp V e) input y =
      if cleanQ y then act V ψ (y ∘ e)*α (y ∘ d)*(∏ j, qexKet (q:=q) w (y ∘ Q j)) else 0 := by sorry
