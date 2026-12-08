-- Prove2me | Theorems.hex_7a.hex_1e.Thm_AntiSymCheap_theorem_16
-- name    : AntiSymCheap.theorem_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:27.086591+00:00
-- url     : https://prove2.me/theorems/7a1e3cec-aedb-5c20-9156-90ef0076d7a9
-- title:
--   Theorem 16: optimal qudit purity amplification by repeated anti-symmetrization: $\|\rho'-\rho_{\rm opt}\|_1\le\delta$, with gate counts
-- statement:
--   Let $d,n\ge1$, $W$ admissible and $\delta\in(0,1]$.
--   1. For every state $\rho$ on $\mathbb C^d$, Algorithm 6 on $\rho^{\otimes n}$ returns $\rho'$ with $\|\rho'-\rho_{\rm opt}\|_1\le\delta$ (Eq. (94)). Here $\rho_{\rm opt}$ is the output of the optimal purity amplification protocol of [Li+25]: the register of the bottom box of the rightmost column of the state of Eq. (95).
--   2. Every run uses at most $2n\lceil nd\log(2nd/\delta)\rceil$ controlled-SWAP operations.
--   3. T-count $O(n^2d\log(d)\log^2(nd/\delta))$: an absolute $C$ and, for all $d,n,\delta$, a Clifford+T implementation with the same accuracy and at most $C\,n^2d\log(d)\log^2(nd/\delta)$ T gates on every branch.
--
--   Differences from the source:
--   - encoding: registers as sets of qudits that move between registers → a classical-quantum state on the fixed n-qudit space indexed by the content S of the anti-symmetric register; the outcome-k output is the reduced state of the register qudits in increasing order; reason: the algorithms only relabel qudits; the returned state is anti-symmetric, so P_σ X P_σ† = X and the order of the register does not change it
--   - reading: Algorithm 1 step 1: "Let W be any unitary preparing the uniform superposition" → the algorithms take a family W of such unitaries (IsPrepFamily W) and the statement holds for every such family; reason: the paper leaves W free; the guarantee is claimed for every choice
--   - reading: d, n (not quantified) → d ≥ 1, n ≥ 1; reason: standing assumption: qudits ℂ^d with d ≥ 1, and at least one input qudit
--   - reading: "an accuracy parameter δ" → δ ∈ (0, 1]; reason: the paper gives no range; for δ ≥ 2nd the round count log(2nd/δ) is not positive
--   - reading: log in ⌈nd log(d/ϵ)⌉ and 2n⌈nd log(2nd/δ)⌉ (base not stated) → natural logarithm; reason: the paper fixes no base; the bound changes with the base, so one base is fixed
--   - encoding: Algorithm 3 called "with parameter ϵ = δ/2n" on the unsampled register → Algorithm 3 with ϵ = δ/(2n) and its own number of qudits |U| as its n: ⌈|U| d log(2nd/δ)⌉ repetitions; reason: Algorithm 3's n is the size of its input; Eq. (77) bounds it by the original n
--   - reading: "It requires at most 2n⌈nd log(2nd/δ)⌉ controlled-SWAP operations" → schurCswapCount d n δ ≤ 2n⌈nd log(2nd/δ)⌉: the worst case over all runs (all random choices and outcomes), counting each controlled −P_{(i,k+1)} of U_A in step 2 and again in the correction of step 6 of Algorithm 1; reason: the count of Eq. (77): at most 2k per call of Algorithm 1
--   - reading: "has T-count O(n²d log(d) log²(nd/δ))" → ∃ absolute C > 0 such that for all d, n ≥ 1 and δ ∈ (0, 1] some adaptive Clifford+T circuit (qudits in ⌈log₂ d⌉ qubits, ancillas |0⟩, final ancilla measurement decoded classically) meets the same accuracy guarantee with the same δ and has at most C n² d log(d) log²(nd/δ) T gates on every branch; weight leaving the code space counts as error; reason: the O(·) bound read with every parameter quantified; the paper's rotation-synthesis error (Eq. (78)) is absorbed into the constant
--   - reading: "ρ_opt is the state returned by the optimal quantum purity amplification protocol of [Li+25]" → ρ_opt := the marginal on qudit n of Σ_λ Tr[Π_λρ^{⊗n}] Π_AΠ_λρ^{⊗n}Π_λΠ_A / Tr[Π_AΠ_λρ^{⊗n}Π_λΠ_A] (Eq. (95)), λ traced out; reason: the proof (p. 26) states that [Li+25]'s protocol is equivalent to steps (i)-(iii) and that the state after (i)-(ii) "is exactly" Eq. (95); step (iii) returns the bottom box of the rightmost column, which is the last of the consecutive column blocks
--   - encoding: "Return the last qudit from the purified register" → the reduced state of the largest-index qudit of the last block; reason: the purified register is anti-symmetric, so all its single-qudit marginals coincide
--   - encoding: terms of Eq. (95) with Tr[Π_AΠ_λρ^{⊗n}Π_λΠ_A] = 0 → division by 0 gives 0; reason: by Lemma 21 the denominator vanishes only when Tr[Π_λρ^{⊗n}] = 0, where the term is 0 in the paper as well
--   - encoding: the Clifford+T implementation's output qudit → data qudit 0 of the decoded output; reason: Clifford SWAPs are free, so any designated output qudit costs no T gates
-- source:
--   arXiv:2610.06737v1, Theorem 16, p. 25

import Mathlib
import Definitions.hex_2d.hex_97.Def_AntiSymCheap_CliffordT

/-!
# Theorem 16

arXiv:2610.06737v1, Theorem 16, p. 25 (Algorithm 6, p. 25; proof p. 26).
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Theorem 16 (p. 25): Algorithm 6 is correct — for every `d, n ≥ 1`, every admissible `W`,
every `δ ∈ (0, 1]` and every state `ρ` on `ℂ^d`, on input `ρ^{⊗n}` it returns `ρ'` with
`‖ρ' − ρ_opt‖₁ ≤ δ` (Eq. (94)), `ρ_opt` the output of the optimal purity amplification protocol
of [Li+25] (the last-qudit marginal of Eq. (95)); every run uses at most
`2n⌈nd log(2nd/δ)⌉` controlled-SWAP operations; and it has T-count
`O(n² d log(d) log²(nd/δ))` (an absolute `C` and, for all `d, n ≥ 1`, `δ ∈ (0, 1]`, a
Clifford+T implementation with the same accuracy and at most `C n² d log(d) log²(nd/δ)` T gates
on every branch). -/
theorem theorem_16 :
    (∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ W : PrepFamily, IsPrepFamily W → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
        traceNorm (alg6Out (n := n) d W δ ρ - rhoOpt (n := n) ρ) ≤ δ) ∧
    (∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (schurCswapCount d n δ : ℝ) ≤ 2 * n * ⌈(n : ℝ) * d * Real.log (2 * n * d / δ)⌉₊) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ d n : ℕ, 1 ≤ d → ∀ hn : 1 ≤ n, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ (a : ℕ) (A : ConstOverheadCompile.Main.AdaptiveCircuit
          ConstOverheadCompile.Main.Supplement.CliffordTS (n * qubitsPerQudit d + a)),
        IsCliffordTPurifier d n δ A (by omega) ∧ (tCount A : ℝ) ≤ tBound C d n δ) := by sorry

end AntiSymCheap
