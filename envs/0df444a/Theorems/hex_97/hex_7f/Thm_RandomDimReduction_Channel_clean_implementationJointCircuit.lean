-- Prove2me | Theorems.hex_97.hex_7f.Thm_RandomDimReduction_Channel_clean_implementationJointCircuit
-- name    : RandomDimReduction.Channel.clean_implementationJointCircuit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:16:36.281638+00:00
-- url     : https://prove2.me/theorems/977ff703-d084-546e-b1ed-6a78013370ed
-- title:
--   Clean circuit approximation of the joint Schur and seeded-output unitary
-- statement:
--   Let $n,k,r_d,r_k$ be positive integers with $k\ge 1$, and let $a,p$ be nonnegative integers. Suppose each finite choice bound in the construction has rejection-sampling word width at most $r_k$. Let $U$ be the fixed joint unitary that applies the input coset–Fourier Schur operation and then the seeded output operation, using a shared Specht register. Write $W$ for its qubit width.
--
--   There exist a unitary $V$ on these $W$ qubits and a clean qubit circuit $C$ with identity output-wire order such that
--
--   $$
--   U_C E_C=E_C V,\qquad \max_{x,y}|V_{xy}-U_{xy}|\le 2^{-p},
--   $$
--
--   and
--
--   $$
--   |C|\le W+2P\bigl(p+2(W+2)\bigr),
--   $$
--
--   where $E_C$ is the zero-ancilla input inclusion and $P(t)$ is the shared width plus the explicit input-Schur and seeded-output compiler costs at precision $t$. Circuit size counts gates and wires.
--
--   This provides a counted clean implementation of the fixed joint unitary before the final physical input/output reframe and whole-channel diamond-norm estimate. The unitary $U$ is fixed before the precision parameter $p$.
-- source:
--   Lowe and Tan, Random dimension reduction and learning symmetric properties of quantum states, pinned STOC 2027 submission #994, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/994.pdf, p.15, Section 5.1, Eq.(13) and Theorem 5.1; p.16, Algorithm 5.2, steps 1 and 4. Supporting clean-circuit composition and precision estimate in the constructive proof.

import Definitions.hex_16.hex_b8.Def_RDR_Implementation_Data
set_option autoImplicit false
noncomputable section
open Matrix RandomDimReduction.Channel
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable Classical.decEq

theorem RandomDimReduction.Channel.clean_implementationJointCircuit {n k rd rk : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hrd : 0 < rd) (hrk : 0 < rk) (a precision : ℕ)
    (hwidth : ∀ i,rejectionWidth (implementationChoiceBound n k i) ≤ rk) :
    ∃ (V : Matrix.unitaryGroup (Bits (implementationJointWidth n k rd rk a)) ℂ)
      (C : Circuit (implementationJointWidth n k rd rk a) (implementationJointWidth n k rd rk a)),
      circuitSize C ≤ implementationJointCircuitCost n k rd rk a precision ∧ (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(V : Op (Bits (implementationJointWidth n k rd rk a))) ∧
      ∀ x y,‖(V : Op (Bits (implementationJointWidth n k rd rk a))) x y-
        (implementationJointUnitary n k rd rk a hn : Op (Bits (implementationJointWidth n k rd rk a))) x y‖ ≤ ((2 : ℝ)^precision)⁻¹ := by sorry
