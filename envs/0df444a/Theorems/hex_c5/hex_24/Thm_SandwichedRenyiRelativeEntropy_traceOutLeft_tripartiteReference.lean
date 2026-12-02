-- Prove2me | Theorems.hex_c5.hex_24.Thm_SandwichedRenyiRelativeEntropy_traceOutLeft_tripartiteReference
-- name    : SandwichedRenyiRelativeEntropy.traceOutLeft_tripartiteReference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:44.008395+00:00
-- url     : https://prove2.me/theorems/c524ce4f-a1be-5e8f-ade1-f8908dfe8a6b
-- title:
--   Sandwiched Renyi Relative Entropy: trace Out Left tripartite Reference
-- statement:
--   Tracing out A commutes with tensoring the reference by Y_C.
--   An auxiliary identity (partial trace / tensor-association bookkeeping) used in the proof
--   of the tripartite SSA; not itself a theorem of the paper.
--   Source context: main.tex:204–218.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/TripartiteSSA.lean#L37-L56
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/TripartiteSSA.lean#L37-L56

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Definitions.hex_10.hex_98.Def_Quantum_QuantumEntropy_SandwichedRenyi_TripartiteSSA
set_option autoImplicit true
open QuantumState QuantumChannel VonNeumann TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder
open SandwichedRenyiRelativeEntropy
universe u
variable {A B C : Type u} [Qudit A] [Qudit B] [Qudit C]

theorem SandwichedRenyiRelativeEntropy.traceOutLeft_tripartiteReference (X : L (A ⊗[ℂ] B)) (Y : L C) :
    traceOutLeft (tripartiteReference X Y) = TensorProduct.map (traceOutLeft X) Y := by sorry
