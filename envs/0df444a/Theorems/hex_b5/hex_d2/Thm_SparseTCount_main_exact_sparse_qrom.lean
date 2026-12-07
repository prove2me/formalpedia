-- Prove2me | Theorems.hex_b5.hex_d2.Thm_SparseTCount_main_exact_sparse_qrom
-- name    : SparseTCount.main_exact_sparse_qrom
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:51.009717+00:00
-- url     : https://prove2.me/theorems/b5d25bb2-bb7b-5ab2-ba36-75964b27c3a2
-- title:
--   Optimal T count of exact sparse QROM: $\Theta(n+\min\{s,\sqrt{s(m+\log(2^{n+1}/s))}\})$
-- statement:
--   Write
--   $$f(n,m,s)=n+\min\Big\{s,\ \sqrt{s\big(m+\log_2(2^{n+1}/s)\big)}\Big\}.$$
--   There are absolute constants $C$ and $c>0$ such that for all $n,m,s$ with $m\ge2$ and $4\le s\le2^n$:
--
--   1. **Upper bound.** Every data vector $d:\{0,1\}^n\to\{0,1\}^m$ with $|\operatorname{supp}(d)|\le s$ has an exact unitary Clifford+T implementation of $O_d$ with clean ancillas, $W|x\rangle|0^m\rangle|0^a\rangle=|x\rangle|d_x\rangle|0^a\rangle$ for all $x$, using at most $C\,f(n,m,s)$ $T$ gates.
--   2. **Lower bound.** Some data vector $d$ with $|\operatorname{supp}(d)|\le s$ is such that every exact adaptive Clifford+T implementation $\mathcal A$ of $O_d$ (any number of ancillas, mid-circuit measurements and classically controlled operations) has expected T count, maximized over inputs in $\mathcal H=\operatorname{span}\{|x\rangle|0^m\rangle|0^a\rangle\}$, at least $c\,f(n,m,s)$:
--   $$T_{\mathcal H}(\mathcal A)\ \ge\ c\,f(n,m,s).$$
--
--   So the worst-case T count of exact $s$-sparse QROM is $\Theta(f(n,m,s))$ throughout the sparsity range, and adaptivity does not help.
--
--   Differences from the source:
--   - reading: 'the optimal T count is Θ(n + min{s, √(s(m + log(2^{n+1}/s)))})' (abstract; Table 1 row 'Sparse QROM (exact)', worst-case bounds for m ≥ 2, 4 ≤ s ≤ 2^n) → ∃ C, c > 0 absolute before n, m, s: (every d with |supp d| ≤ s has an exact unitary implementation with ≤ C f T gates) ∧ (some d with |supp d| ≤ s forces T_H ≥ c f on every exact adaptive implementation); reason: Θ of a worst-case cost is the conjunction of a uniform upper bound and a uniform lower bound; Theorem 3.2 states the upper bound for support exactly S with |S| ≥ 2, and the goal asks it for every s-sparse table (Definition 2.5: |supp(d)| ≤ s)
--   - encoding: ‖E_d|_H − Φ_d‖_⋄ ≤ ε with ‖M‖_⋄ = sup_{k≥1} sup_{X≠0} ‖(M ⊗ I_k)(X)‖₁/‖X‖₁ (pp. 9, 12–13) → for every k ≥ 1 and every X supported on ℂ^k ⊗ H: ‖(id_k ⊗ E)(X) − (id_k ⊗ Φ)(X)‖₁ ≤ ε ‖X‖₁, Φ(X) = V X V† with V the partial isometry |x⟩|0^m⟩|0^a⟩ ↦ |x⟩|d_x⟩|0^a⟩; reason: the universal form of 'sup ≤ ε'; on operators supported on H, O_d X O_d† = V X V† for every unitary extension O_d; the reference system is written first, which does not change trace norms
--   - encoding: T_H(A) = sup_{ρ ∈ D(H)} T_ρ(A) (p. 10) → expTOn A B = sSup of the expected T counts over density operators ρ with P_H ρ = ρ; reason: the set is nonempty and bounded above by the worst-case T count of the finite tree, so sSup is the supremum
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
--   - encoding: addresses x ∈ {0,1}^n, data d_x ∈ {0,1}^m, registers |x⟩|z⟩|0^a⟩ → Qubits n = Fin n → Bool; the basis state reg3 x z w = Fin.append (Fin.append x z) w on n + m + a wires; reason: notation only
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Main result: optimal T count of exact sparse QROM (abstract; Table 1), p. 4

import Mathlib
import Definitions.hex_c9.hex_a2.Def_SparseTCount_QROM

namespace SparseTCount

open QAlgorithms

/-- Main result (arXiv:2607.28260v2, abstract p. 1 and Table 1 p. 4; Theorems 3.2 and 5.3): the
worst-case T count of exact `s`-sparse QROM with `n`-bit addresses and `m`-bit data is
`Θ(n + min{s, √(s(m + log₂(2^{n+1}/s)))})` for all `m ≥ 2` and `4 ≤ s ≤ 2^n`. There are absolute
constants `C, c > 0` such that, with `f = n + min{s, √(s(m + log₂(2^{n+1}/s)))}`:
every data vector with `|supp d| ≤ s` has an exact unitary Clifford+T implementation of `O_d` with
at most `C f` T gates, and some data vector with `|supp d| ≤ s` forces every exact adaptive
implementation of `O_d` to have expected T count, maximized over inputs in `H`, at least `c f`. -/
theorem main_exact_sparse_qrom :
    ∃ C c : ℝ, 0 < c ∧
      ∀ n m s : ℕ, 2 ≤ m → 4 ≤ s → s ≤ 2 ^ n →
        (∀ d : DataVec n m, (supp d).card ≤ s →
          ∃ (a : ℕ) (W : UCircuit (n + m + a)), IsExactQROMCircuit W d Set.univ ∧
            (tCount W : ℝ) ≤
              C * (n + min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s)))))) ∧
        (∃ d : DataVec n m, (supp d).card ≤ s ∧
          ∀ (a : ℕ) (A : ACircuit (n + m + a)), IsAdaptiveQROM A d Set.univ 0 →
            c * (n + min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s))))) ≤
              expTOn A (qromInputs (m := m) (a := a) Set.univ)) := by sorry

end SparseTCount
