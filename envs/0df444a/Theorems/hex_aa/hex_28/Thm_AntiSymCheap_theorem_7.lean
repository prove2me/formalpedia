-- Prove2me | Theorems.hex_aa.hex_28.Thm_AntiSymCheap_theorem_7
-- name    : AntiSymCheap.theorem_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:46.646618+00:00
-- url     : https://prove2.me/theorems/aa282fbc-fd72-5d76-9736-5fa3f807d25d
-- title:
--   Theorem 7: anti-symmetrization with copy re-use (Algorithm 3) from $n\ge Cr/\lambda_{\min}$ copies, success $\ge1-(\epsilon+e^{-cn\lambda_{\min}})$
-- statement:
--   1. **Correctness.** For every $d$, $n$, admissible $W$, confidence parameter $\epsilon$ and $n$-qudit state $X$, every outcome-$k$ output of Algorithm 3 is anti-symmetric on its $k$ qudits.
--   2. There are absolute constants $C>0$ and $c>0$ with the following property. Take any $d\ge1$, any admissible $W$, any state $\rho=\sum_{i=1}^r\lambda_i|\varphi_i\rangle\langle\varphi_i|$ on $\mathbb C^d$ of rank $r$ with minimum non-zero eigenvalue $\lambda_{\min}$, any $\epsilon\in(0,1]$ and any $n\ge Cr/\lambda_{\min}$. Then on $\rho^{\otimes n}$, Algorithm 3 returns $k=r$ qudits in the state proportional to $\Pi^r_{\rm anti}(|\varphi_1\rangle\otimes\cdots\otimes|\varphi_r\rangle)$ with probability $p\ge1-(\epsilon+\exp(-c\,n\lambda_{\min}))$.
--
--   Differences from the source:
--   - encoding: registers as sets of qudits that move between registers → a classical-quantum state on the fixed n-qudit space indexed by the content S of the anti-symmetric register; the outcome-k output is the reduced state of the register qudits in increasing order; reason: the algorithms only relabel qudits; the returned state is anti-symmetric, so P_σ X P_σ† = X and the order of the register does not change it
--   - reading: Algorithm 1 step 1: "Let W be any unitary preparing the uniform superposition" → the algorithms take a family W of such unitaries (IsPrepFamily W) and the statement holds for every such family; reason: the paper leaves W free; the guarantee is claimed for every choice
--   - encoding: ρ of rank r with minimum non-zero eigenvalue λ_min, ρ = Σ_{i≤r} λ_i|φ_i⟩⟨φ_i| (Eqs. (29), (37)) → hypotheses IsSpectralDecomp ρ λ φ (orthonormal φ_i, λ_i > 0, ρ = Σ λ_i|φ_i⟩⟨φ_i|) and IsMinOf λ λ_min, for every such decomposition; reason: r and λ_min are the rank and least non-zero eigenvalue for every decomposition; quantifying over all decompositions covers degenerate spectra
--   - encoding: "returns the unique anti-symmetric state over the support of ρ with probability at least p₀"; "a state proportional to Π^r_anti(|φ_1⟩⊗⋯⊗|φ_r⟩)" → the outcome-r output equals p·|v⟩⟨v|/⟨v|v⟩ with v = Π^r_anti(φ_1⊗⋯⊗φ_r) and p ≥ p₀; reason: the unnormalized outcome-r output is the probability of that outcome times the returned state
--   - reading: log in ⌈nd log(d/ϵ)⌉ and 2n⌈nd log(2nd/δ)⌉ (base not stated) → natural logarithm; reason: the paper fixes no base; the bound changes with the base, so one base is fixed
--   - reading: "exp(−Ω(nλ_min))" and "provided n ≥ Cr/λ_min for a sufficiently large constant C > 0" → ∃ C > 0, ∃ c > 0 (absolute, chosen before d, W, ρ, ϵ, n) with p ≥ 1 − (ϵ + exp(−c n λ_min)) for every n ≥ C r/λ_min; reason: Ω(·) and "sufficiently large constant" are existential absolute constants; every other quantity is quantified
--   - reading: "a confidence parameter ϵ" → ϵ ∈ (0, 1] in the second clause; reason: the paper gives no range; the round count uses log(d/ϵ) ≥ 0
--   - generalization: correctness for inputs of the paper's Algorithm 3 (an n-qudit state and a confidence parameter) → anti-symmetry of every output for every n-qudit density input and every real ϵ (including ϵ outside (0, 1], where the round count may be 0); reason: the printed correctness claim is the case ϵ ∈ (0, 1]
-- source:
--   arXiv:2610.06737v1, Theorem 7, p. 14

import Mathlib
import Definitions.hex_1b.hex_c4.Def_AntiSymCheap_Algorithms

/-!
# Theorem 7

arXiv:2610.06737v1, Theorem 7, p. 14 (Algorithm 3, p. 14; proof p. 20).
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Theorem 7 (p. 14): Algorithm 3 is correct — on every `n`-qudit input and every confidence
parameter, every outcome-`k` output is anti-symmetric on its `k` qudits. Furthermore there are
absolute constants `C > 0` and `c > 0` such that, for every `d ≥ 1`, every admissible `W`, every
`ρ = Σ_{i=1}^r λ_i|φ_i⟩⟨φ_i|` of rank `r` with minimum non-zero eigenvalue `λ_min`, every
`ϵ ∈ (0, 1]` and every `n ≥ C r/λ_min`, Algorithm 3 on `ρ^{⊗n}` returns `k = r` qudits in the
state proportional to `Π^r_anti(|φ_1⟩ ⊗ ⋯ ⊗ |φ_r⟩)` with probability
`p ≥ 1 − (ϵ + exp(−c n λ_min))`. -/
theorem theorem_7 :
    (∀ (d n : ℕ) (W : PrepFamily), IsPrepFamily W → ∀ (ϵ : ℝ) (X : Op d n), IsDensityMatrix X →
      ∀ k : ℕ, antiProjOn d Finset.univ * alg3Out d W ϵ X k * antiProjOn d Finset.univ =
        alg3Out d W ϵ X k) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ d : ℕ, 1 ≤ d → ∀ W : PrepFamily, IsPrepFamily W →
      ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
      ∀ (r : ℕ) (lam : Fin r → ℝ) (φ : Fin r → Fin d → ℂ), IsSpectralDecomp ρ lam φ →
      ∀ lamMin : ℝ, IsMinOf lam lamMin → ∀ ϵ : ℝ, 0 < ϵ → ϵ ≤ 1 →
      ∀ n : ℕ, C * r / lamMin ≤ n →
        ∃ p : ℝ, 1 - (ϵ + Real.exp (-(c * n * lamMin))) ≤ p ∧
          alg3Out d W ϵ (tensorPow ρ n) r = (p : ℂ) • rankOneProj (antiTarget φ)) := by sorry

end AntiSymCheap
