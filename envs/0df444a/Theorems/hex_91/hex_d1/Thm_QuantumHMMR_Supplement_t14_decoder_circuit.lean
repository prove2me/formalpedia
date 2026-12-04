-- Prove2me | Theorems.hex_91.hex_d1.Thm_QuantumHMMR_Supplement_t14_decoder_circuit
-- name    : QuantumHMMR.Supplement.t14_decoder_circuit
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T14:07:40.350149+00:00
-- url     : https://prove2.me/theorems/91d13de4-85da-5ef5-8e31-c503e867b48c
-- title:
--   A uniform copy-test circuit that learns a binary-field phase state from derivative measurements
-- statement:
--   Let $m = 2\cdot 3^{\lceil\log_3 n\rceil}$ and identify a seed $g$ (a $2t\times m$ array of bits) with a polynomial of degree $<2t$ over $\mathbb F_2[X]/(X^m+X^{m/2}+1)$, its $j$-th coefficient being $\sum_i g_{ji}X^i$. A string $x\in\{0,1\}^n$ is the element $\sum_i x_iX^i$, and $d_g(x)$ is $-1$ to the constant coefficient of the reduced value of that polynomial at $x$. All of this is written out in the statement.
--
--   There is a uniform polynomial-time family $D(n,t)$ of copy tests, indexed by the word $1^n01^t$, such that for all $n\ge 64$ and $1\le t\le 2^{n/4-4}$:
--
--   1. $D(n,t)$ uses $32nt+1$ copies of an $n$-qubit state;
--   2. there is a function $\mathrm{dec}$ from the $32nt$ outcomes $o_k=(h_k,x_k,b_k)$ to an optional seed which returns a seed satisfying all equations $d_g(x_k)\,d_g(x_k\oplus h_k)=(-1)^{b_k}$ whenever some seed satisfies them all;
--   3. for every unit vector $\psi$, the acceptance probability of $D(n,t)$ on copies of $\psi$ equals
--   $$\sum_{o}\Big(\prod_k\frac{|\psi(x_k)+(-1)^{b_k}\psi(x_k\oplus h_k)|^2}{4\cdot 2^n}\Big)\,F(o),$$
--   where $F(o)$ is the squared overlap of $\psi$ with the state obtained from the uniform superposition by applying the diagonal $d_g$ for $g=\mathrm{dec}(o)$, and $F(o)=0$ if $\mathrm{dec}(o)$ is empty.
--
--   Here $\oplus$ is bitwise exclusive or. The statement only asserts the behaviour of the circuit; the probability that a consistent seed has large overlap with the state is not part of it.
-- source:
--   Step used in the proof of Theorem 1.4 of Dujmovic, Haferkamp and Poremba, "On the pseudorandomness of simple quantum processes" (arXiv:2610.02100); the circuit is our own construction, not a statement of the paper.

import Mathlib
import Definitions.hex_e3.hex_a1.Def_QAlgorithms_Defs_Fourier
import Definitions.hex_21.hex_10.Def_QuantumHMMR_CopyTest
import Definitions.hex_7c.hex_3f.Def_QuantumHMMR_IsUniformFamily

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 Polynomial

namespace QuantumHMMR.Supplement

theorem t14_decoder_circuit :
    ∃ D : (p : ℕ × ℕ) → CopyTest p.1,
      IsUniformFamily (fun p : ℕ × ℕ => List.replicate p.1 true ++ false :: List.replicate p.2 true)
        (fun p => p.1) D ∧
      ∀ n : ℕ, 64 ≤ n → ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 4 - 4) →
        (D (n, t)).K = 32 * n * t + 1 ∧
        ∃ dec : (Fin (32 * n * t) → Qubits n × Qubits n × Bool) → Option (Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool),
          (∀ o : Fin (32 * n * t) → Qubits n × Qubits n × Bool,
            (∃ g : Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool, ∀ k, (((-1 : ℂ) ^
                ((((∑ j : Fin (2 * t),
                      (∑ i : Fin (2 * 3 ^ Nat.clog 3 n),
                          if g j i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) *
                        (∑ i : Fin n, if (o k).2.1 i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) ^ (j : ℕ)) %ₘ
                    (X ^ (2 * 3 ^ Nat.clog 3 n) + X ^ (3 ^ Nat.clog 3 n) + 1)).coeff 0).val)) *
              ((-1 : ℂ) ^
                ((((∑ j : Fin (2 * t),
                      (∑ i : Fin (2 * 3 ^ Nat.clog 3 n),
                          if g j i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) *
                        (∑ i : Fin n, if (fun i => xor ((o k).2.1 i) ((o k).1 i)) i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) ^ (j : ℕ)) %ₘ
                    (X ^ (2 * 3 ^ Nat.clog 3 n) + X ^ (3 ^ Nat.clog 3 n) + 1)).coeff 0).val)) =
              (-1 : ℂ) ^ (if (o k).2.2 then 1 else 0 : ℕ))) →
              ∃ g : Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool, dec o = some g ∧ ∀ k, (((-1 : ℂ) ^
                ((((∑ j : Fin (2 * t),
                      (∑ i : Fin (2 * 3 ^ Nat.clog 3 n),
                          if g j i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) *
                        (∑ i : Fin n, if (o k).2.1 i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) ^ (j : ℕ)) %ₘ
                    (X ^ (2 * 3 ^ Nat.clog 3 n) + X ^ (3 ^ Nat.clog 3 n) + 1)).coeff 0).val)) *
              ((-1 : ℂ) ^
                ((((∑ j : Fin (2 * t),
                      (∑ i : Fin (2 * 3 ^ Nat.clog 3 n),
                          if g j i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) *
                        (∑ i : Fin n, if (fun i => xor ((o k).2.1 i) ((o k).1 i)) i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) ^ (j : ℕ)) %ₘ
                    (X ^ (2 * 3 ^ Nat.clog 3 n) + X ^ (3 ^ Nat.clog 3 n) + 1)).coeff 0).val)) =
              (-1 : ℂ) ^ (if (o k).2.2 then 1 else 0 : ℕ))) ∧
          ∀ ψ : EuclideanSpace ℂ (Qubits n), ‖ψ‖ = 1 →
            (D (n, t)).accept ψ =
              ∑ o : Fin (32 * n * t) → Qubits n × Qubits n × Bool,
                (∏ k, ‖ψ (o k).2.1 + (-1 : ℂ) ^ (if (o k).2.2 then 1 else 0 : ℕ) *
                    ψ (fun i => xor ((o k).2.1 i) ((o k).1 i))‖ ^ 2 / (4 * 2 ^ n)) *
                (dec o).elim 0 (fun g => ‖inner ℂ (act (Matrix.diagonal fun x : Qubits n => (-1 : ℂ) ^
                ((((∑ j : Fin (2 * t),
                      (∑ i : Fin (2 * 3 ^ Nat.clog 3 n),
                          if g j i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) *
                        (∑ i : Fin n, if x i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) ^ (j : ℕ)) %ₘ
                    (X ^ (2 * 3 ^ Nat.clog 3 n) + X ^ (3 ^ Nat.clog 3 n) + 1)).coeff 0).val))
                  (uniformState (Qubits n))) ψ‖ ^ 2) := by sorry

end QuantumHMMR.Supplement
