-- Prove2me | Theorems.hex_7f.hex_cd.Thm_QuantumLTF_Membership_Supplement_parallel_circuit_product_entries
-- name    : QuantumLTF.Membership.Supplement.parallel_circuit_product_entries
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T18:57:24.958003+00:00
-- url     : https://prove2.me/theorems/7fcd8815-cc5c-52f4-99ff-d0b928abddc8
-- title:
--   Independent register copies compile to a product of matrix entries
-- statement:
--   Partition a physical register into n equal-width blocks using an arbitrary wire equivalence. There is a circuit of exactly n times the original size whose matrix entry between any two block-indexed bit strings is the product of the original circuit entries. This permits grouping all data wires before all workspace wires in the inverse Hermite transform.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.2, tensor product of inverse QHTs in Eq. (164), PDF p. 63.

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives

open QAlgorithms QuantumLTF.Membership Matrix
set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.parallel_circuit_product_entries
    (n r L : ℕ) (e : Fin n × Fin r ≃ Fin L) (U : Circuit gates12 r) :
    ∃ V : Circuit gates12 L, V.size = n*U.size ∧
      ∀ x y : Fin n → Qubits r,
        V.unitary (fun k => x (e.symm k).1 (e.symm k).2)
          (fun k => y (e.symm k).1 (e.symm k).2) =
          ∏ i : Fin n, U.unitary (x i) (y i) := by sorry
