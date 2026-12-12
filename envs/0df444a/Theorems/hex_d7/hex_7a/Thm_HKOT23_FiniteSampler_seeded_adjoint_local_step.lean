-- Prove2me | Theorems.hex_d7.hex_7a.Thm_HKOT23_FiniteSampler_seeded_adjoint_local_step
-- name    : HKOT23.FiniteSampler.seeded_adjoint_local_step
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:26:32.928293+00:00
-- url     : https://prove2.me/theorems/d77a2e15-49fc-560e-8c97-402235c7fe56
-- title:
--   Exact controlled adjoint for a local rational walk step
-- statement:
--   For local gates of arity at most two with denominator five, construct the inverse basis gate and the coherent selector. With h seed bits the selector uses h+1 clean temporary wires and at most a constant times 2^h(h+1) gates.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open Matrix QAlgorithms QuantumLTF.Membership Thm49Primitives

open Classical in
theorem HKOT23.FiniteSampler.seeded_adjoint_local_step :
    ∃ K : ℕ, ∀ {b h : ℕ}, 1 ≤ b →
      ∀ (g : Qubits h → Matrix.unitaryGroup (Qubits b) ℂ),
        (∀ w, ∃ (q : ℕ) (e : Fin q ↪ Fin b) (A : Matrix.unitaryGroup (Qubits q) ℂ),
          q ≤ 2 ∧ (g w).val = embedOp A.val e ∧
          ∀ i j, ∃ re im : Fin 11, A.val i j = ((re.val:ℂ)-5+((im.val:ℂ)-5)*Complex.I)/5) →
        (∀ w, ∃ C : Circuit gates12 b, C.size ≤ 1 ∧ C.unitary = (g w).valᴴ) ∧
        ∀ {s B : ℕ} (loc : Fin h ↪ Fin s) (register : Fin b ↪ Fin B),
          ∃ C : Circuit gates12 (s+B+(h+1)), C.size ≤ 2^h*K*(h+1) ∧
            ∀ (r r' : Qubits s) (x y : Qubits B) (a : Qubits (h+1)),
              C.unitary (Fin.append (Fin.append r' y) a) (Fin.append (Fin.append r x) (fun _ => false)) =
                if r'=r ∧ a=(fun _ => false) then (embedOp (g (r ∘ loc)).valᴴ register) y x else 0 := by sorry
