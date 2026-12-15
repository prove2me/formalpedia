-- Prove2me | Theorems.hex_64.hex_57.Thm_HamSimLCU_theorem_13
-- name    : HamSimLCU.theorem_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:52.789859+00:00
-- url     : https://prove2.me/theorems/645706c4-5bc6-56f7-9ed4-1e52151d9da4
-- title:
--   Theorem 13 (corrected: bound $1-(|\sum C|/\sum|C|+\Delta)^2$, equal to $4\kappa/(\kappa+1)^2$ for identical $U_q$) — optimality of Figure 3 protocols
-- statement:
--   Let $C_0,\dots,C_k$ be real and let $U_0,\dots,U_k$ be unitaries with $\|U_q-U_0\|\le\Delta$ for all $q$. Consider a circuit of the form of Figure 3: an ancilla $\mathbb C^{k+1}$ prepared by a unitary $A$, then $\sum_m|m\rangle\langle m|\otimes U_m$, then a unitary $B$, with success on outcome $0$. Suppose it implements $V=\sum_qC_qU_q$, i.e. $B_{0,q}A_{q,0}=KC_q$ for all $q$ with $K>0$ (A3). Then on every unit input its failure probability is at least $1-\big(|\sum_qC_q|/\sum_q|C_q|+\Delta\big)^2$. If all $U_q$ are equal, it is at least $4\kappa/(\kappa+1)^2$.
--
--   Differences from the source:
--   - correction: every Figure-3 protocol implementing V fails with probability at least 4κ/(κ+1)² → failure ≥ 1 − (|∑_q C_q|/∑_q |C_q| + ∆)² whenever ‖U_q − U_0‖ ≤ ∆ for all q, and ≥ 4κ/(κ+1)² when all U_q are equal (∆ = 0); reason: the printed claim is false: k = 1, C = (1, −1), U_1 = −U_0, A = Hadamard, B = [[1/√2, −1/√2], [1/√2, 1/√2]] give B_{00}A_{00} = 1/2 = K·1, B_{01}A_{10} = −1/2 = K·(−1), K = 1/2 and success probability ‖½(U_0 − U_1)ψ‖² = 1, while 4κ/(κ+1)² = 1; step (A7) bounds ‖∑_j K C_j U_j ψ‖ by |∑_j C_j|/∑_j |C_j|, which needs the U_j to coincide, and the appendix itself claims optimality only 'in the limit of small ∆' (p. 15); the corrected bound equals the printed one at ∆ = 0; excluded cases: none (every protocol is covered, with the bound weakened by ∆)
--   - generalization: k + 1 a power of 2 (Figure 3) → any k ≥ 0 (ancilla ℂ^{k+1}); reason: the proof pads to a power of 2 with zero coefficients; the power-of-2 case is a special case
--   - generalization: U_q in ℂ^(2^n×2^n) → matrices over any finite index type ι; reason: the n-qubit case is ι = Fin (2^n)
--   - reading: a protocol 'for implementing V' with failure probability P₋ → unitaries A, B with B_{0,q} A_{q,0} = K C_q (K > 0) for all q (A3); failure probability 1 − ‖(⟨0|⊗1) W (|0⟩⊗ψ)‖² for a unit ψ; reason: Eqs. (A2)-(A3) and (A7) define success as outcome 0 of this circuit
--   - encoding: κ = Σ₊/Σ₋ → Lean's x/0 = 0 gives κ = 0 when Σ₋ = 0, where the second bound is 0; reason: only the undefined case is affected
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Theorem 13, p. 15 (Appendix A, Figure 3 and Eqs. (A2)-(A8), pp. 15-17)

import Mathlib
import Definitions.hex_64.hex_27.Def_HamSimLCU_Circuits

/-!
# Theorem 13 (arXiv:1202.5822v1, p. 15), corrected

A circuit of the form of Figure 3 (ancilla `ℂ^{k+1}` prepared by a unitary `A`, select-`U`, a
unitary `B`, success on outcome `0`) that implements `V = ∑_{q=0}^{k} C_q U_q`
(`B_{0,q} A_{q,0} = K C_q` for all `q`, with `K > 0`) fails with probability at least
`1 − (|∑_q C_q| / ∑_q |C_q| + ∆)²` whenever `‖U_q − U_0‖ ≤ ∆` for all `q`. When all `U_q` are
equal (`∆ = 0`) this is the printed bound `4κ/(κ+1)²`.

The printed claim (failure `≥ 4κ/(κ+1)²` for all unitaries) is false: `k = 1`, `C = (1, −1)`,
`U_1 = −U_0`, `A` the Hadamard matrix and `B = [[1/√2, −1/√2], [1/√2, 1/√2]]` give `K = 1/2`
and success probability `1`, while `4κ/(κ+1)² = 1`.
-/

namespace HamSimLCU

open Matrix

theorem theorem_13 {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (C : Fin (k + 1) → ℝ)
    (U : Fin (k + 1) → Matrix ι ι ℂ) (hU : ∀ q, U q ∈ Matrix.unitaryGroup ι ℂ)
    (A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hA : A ∈ Matrix.unitaryGroup (Fin (k + 1)) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin (k + 1)) ℂ) (K : ℝ) (hK : 0 < K)
    (hAB : ∀ q, B 0 q * A q 0 = (K : ℂ) * (C q : ℂ)) (Δ : ℝ)
    (hΔ : ∀ q, SparseHamSim.opNorm (U q - U 0) ≤ Δ) (ψ : ι → ℂ) (hψ : SparseHamSim.IsUnitVec ψ) :
    1 - (|∑ q, C q| / ∑ q, |C q| + Δ) ^ 2 ≤ 1 - fig3SuccessProb A B U ψ ∧
    ((∀ q, U q = U 0) → 4 * kappa C / (kappa C + 1) ^ 2 ≤ 1 - fig3SuccessProb A B U ψ) := by sorry

end HamSimLCU
