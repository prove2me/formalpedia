-- Prove2me | Theorems.hex_8b.hex_82.Thm_SparseTCount_theorem_4_13
-- name    : SparseTCount.theorem_4_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:02.565352+00:00
-- url     : https://prove2.me/theorems/8b82a974-2b8a-5457-be5a-d0dbd854a469
-- title:
--   Theorem 4.13 — quantum rejection sampling with sparse $\pi$: $O(\min\{s,\sqrt{s\log(2/\delta)}\}+\log(2/\delta))$ T gates per postselection
-- statement:
--   There is an absolute constant $C>0$ such that the following holds. Let $\pi\ge0$ be a known amplitude vector with $\|\pi\|_2=1$ and support $S$, $s=|S|$; let $\epsilon$ be known with $0\le\epsilon_k\le\pi_k$ and $\epsilon\ne0$; let the black box $U$ with $U|0^q\rangle=|\pi^\xi\rangle|0^w\rangle$ act on $q$ qubits including its workspace; and let $0<\delta<1$.
--
--   1. The postselection subroutine can be implemented by a unitary Clifford+T circuit on the label register and fresh ancillas with at most $C\big(\min\{s,\sqrt{s\log_2(2/\delta)}\}+\log_2(2/\delta)\big)$ $T$ gates such that, for every family of unknown states $|\xi_k\rangle$, postselection succeeds with nonzero amplitude and the conditional output is within trace distance $C\delta/\|\epsilon\|_2$ of $|\epsilon^\xi\rangle$.
--   2. Consequently $|\epsilon^\xi\rangle$ can be prepared (with clean workspace and ancillas) within trace distance $C\delta/\|\epsilon\|_2$, for every family $|\xi_k\rangle$ and every such black box, by a circuit making at most $C/\|\epsilon\|_2$ (uncontrolled) calls to $U$ or $U^\dagger$ and using at most
--   $$\frac{C\big(\min\{s,\sqrt{s\log_2(2/\delta)}\}+\log_2(2/\delta)+q\big)}{\|\epsilon\|_2}$$
--   $T$ gates.
--
--   Differences from the source:
--   - encoding: labels k ∈ [N]; register |k⟩ → labels are ℓ-bit strings; [N] padded to 2^ℓ labels with zero amplitude; reason: unused labels carry amplitude 0 in π and ϵ, so s, ‖ϵ‖₂, |π^ξ⟩ and |ϵ^ξ⟩ are unchanged
--   - reading: 'the postselection subroutine … conditioned on successful postselection, its output state has trace-distance error O(δ/‖ϵ‖₂)' → a unitary Clifford+T circuit P on the label register and b ancillas (the unknown register untouched), the ancillas postselected on |0^b⟩; the normalized postselected vector is within trace distance C δ/‖ϵ‖₂ of |ϵ^ξ⟩ for every family of unit vectors ξ_k, and the postselected vector is nonzero; reason: the subroutine of Algorithm 4.4 (p. 35) with π, ϵ known and ξ unknown; postselection on any fixed basis outcome reduces to |0^b⟩ by X gates; 'conditioned on success' presupposes success has positive probability
--   - reading: 'the state |ϵ^ξ⟩ can be prepared … together with O(1/‖ϵ‖₂) calls to the black-box preparation of |π^ξ⟩ and its inverse' → a unitary oracle circuit over {H, S, CNOT, T} and uncontrolled calls to U and U† (no controlled call), at most C/‖ϵ‖₂ calls, T count of the gate steps ≤ C(…)/‖ϵ‖₂, whose output on |0⟩ is within trace distance C δ/‖ϵ‖₂ of |ϵ^ξ⟩|0^w⟩|0^b⟩ for every ξ and every black box U with U|0^q⟩ = |π^ξ⟩|0^w⟩; reason: the T count treats the black box as an oracle (p. 34); the success amplitude ‖ϵ̃‖₂ is known classically, so amplitude amplification can be made deterministic
--   - reading: O(δ/‖ϵ‖₂), O(·) T counts and call counts → one absolute constant C for all of them; reason: the paper's O is absolute
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Theorem 4.13, p. 34

import Mathlib
import Definitions.hex_f6.hex_b3.Def_SparseTCount_Circuits
import Definitions.hex_02.hex_16.Def_SparseTCount_RejectionSampling

namespace SparseTCount

open QAlgorithms ConstOverheadCompile.Main.Supplement

/-- Theorem 4.13 (arXiv:2607.28260v2, p. 34). There is an absolute constant `C` such that the
following holds. Let `π ≥ 0` be a known unit amplitude vector on the `2^ℓ` labels with support `S`,
`s = |S|`, let `ϵ` be a known vector with `0 ≤ ϵ_k ≤ π_k` and `ϵ ≠ 0`, let the black box preparing
`|π_ξ⟩ = Σ_k π_k |ξ_k⟩|k⟩` act on `q = r + ℓ + w` qubits (workspace included), and let `0 < δ < 1`.
1. The postselection subroutine (a unitary Clifford+T circuit on the label register and fresh
   ancillas, followed by postselection of the ancillas) has T count
   `≤ C (min{s, √(s log₂(2/δ))} + log₂(2/δ))`, and for every family of unknown unit vectors `|ξ_k⟩`
   the postselection succeeds with nonzero amplitude and the conditional output is within trace
   distance `C δ / ‖ϵ‖₂` of `|ϵ_ξ⟩ = Σ_k ϵ_k |ξ_k⟩|k⟩ / ‖ϵ‖₂`.
2. Consequently a circuit over Clifford+T and uncontrolled calls to the black box and its inverse,
   making at most `C / ‖ϵ‖₂` calls to it and using at most
   `C (min{s, √(s log₂(2/δ))} + log₂(2/δ) + q) / ‖ϵ‖₂` T gates, prepares `|ϵ_ξ⟩` (with clean
   workspace and ancillas) within trace distance `C δ / ‖ϵ‖₂`, for every family `|ξ_k⟩` and every
   black box with `U |0^q⟩ = |π_ξ⟩|0^w⟩`. -/
theorem theorem_4_13 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r ℓ w : ℕ) (π ϵ : Qubits ℓ → ℝ), (∀ k, 0 ≤ π k) → rnorm π = 1 →
        (∀ k, 0 ≤ ϵ k ∧ ϵ k ≤ π k) → ϵ ≠ 0 → ∀ δ : ℝ, 0 < δ → δ < 1 →
        (∃ (b : ℕ) (P : UCircuit (ℓ + b)),
          (tCount P : ℝ) ≤ C * (min ((Finset.univ.filter fun k => π k ≠ 0).card : ℝ)
              (Real.sqrt ((Finset.univ.filter fun k => π k ≠ 0).card * Real.logb 2 (2 / δ))) +
            Real.logb 2 (2 / δ)) ∧
          ∀ ξ : Qubits ℓ → Qubits r → ℂ, (∀ k, IsUnitVec (ξ k)) →
            postselOut P π ξ ≠ 0 ∧
            WildeQIT.traceNorm (pureDM (normalize (postselOut P π ξ)) - pureDM (epsState ϵ ξ)) / 2
              ≤ C * δ / rnorm ϵ) ∧
        (∃ (b : ℕ) (c : OracleCircuit CliffordTS (fun _ : Fin 1 => r + ℓ + w) (r + ℓ + w + b)),
          (∀ st ∈ c, ∀ (k : Fin 1) (adj : Bool) (ctl : Option (Fin (r + ℓ + w + b)))
              (wires : Fin (r + ℓ + w) ↪ Fin (r + ℓ + w + b)) (hc : ∀ x, ctl = some x → x ∉ Set.range wires),
              st = .query k adj ctl wires hc → ctl = none) ∧
          (c.queryCount 0 : ℝ) ≤ C / rnorm ϵ ∧
          (oracleTCount c : ℝ) ≤ C * (min ((Finset.univ.filter fun k => π k ≠ 0).card : ℝ)
              (Real.sqrt ((Finset.univ.filter fun k => π k ≠ 0).card * Real.logb 2 (2 / δ))) +
            Real.logb 2 (2 / δ) + (r + ℓ + w : ℕ)) / rnorm ϵ ∧
          ∀ ξ : Qubits ℓ → Qubits r → ℂ, (∀ k, IsUnitVec (ξ k)) →
            ∀ U : Matrix (Qubits (r + ℓ + w)) (Qubits (r + ℓ + w)) ℂ, IsPrepOracle U π ξ →
              WildeQIT.traceNorm (pureDM (fun y => c.unitary (fun _ => U) y (zeros (r + ℓ + w + b))) -
                  pureDM (padZero b (padZero w (epsState ϵ ξ)))) / 2 ≤ C * δ / rnorm ϵ) := by sorry

end SparseTCount
