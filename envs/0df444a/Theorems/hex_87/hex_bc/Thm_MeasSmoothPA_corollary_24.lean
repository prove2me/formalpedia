-- Prove2me | Theorems.hex_87.hex_bc.Thm_MeasSmoothPA_corollary_24
-- name    : MeasSmoothPA.corollary_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:37.220841+00:00
-- url     : https://prove2.me/theorems/87bce176-f48c-54e4-9789-39cd4c45ea58
-- title:
--   Corollary 24 — second-order expansion $\ell_\varepsilon(\rho^{\otimes n})=nH+\sqrt{nV}\Phi^{-1}(\varepsilon)+O(\log n)$, attained by 2*-universal hashing (148)
-- statement:
--   **Corollary 24.** For any CQ state $\rho_{XE}$ and any $\varepsilon\in(0,1)$, the second-order expansion of extractable randomness under trace distance is
--   $$\ell_\varepsilon(\rho_{XE}^{\otimes n})=nH(X|E)_\rho+\sqrt{nV(X|E)_\rho}\,\Phi^{-1}(\varepsilon)+O(\log n),\tag{148}$$
--   with 2*-universal hashes being optimal among all choices of hash functions. Here $V(X|E)_\rho=V(\rho_{XE}\|\mathbb 1_X\otimes\rho_E)$ with $V(\rho\|\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)^2-D(\rho\|\sigma)^2$, and $\Phi^{-1}$ is the inverse of the standard normal cumulative distribution function.
--
--   **Formalization Note** There is a constant $C$ (depending on $\rho_{XE}$ and $\varepsilon$) such that for all $n\ge2$: $\ell_\varepsilon(\rho^{\otimes n})\le nH+\sqrt{nV}\Phi^{-1}(\varepsilon)+C\log n$, $\ell_\varepsilon(\rho^{\otimes n})\ge nH+\sqrt{nV}\Phi^{-1}(\varepsilon)-C\log n$, and the same lower bound for $\ell^{\mathfrak F}_\varepsilon(\rho^{\otimes n})$ with $\mathfrak F$ the 2*-universal families. No assumption $V(X|E)_\rho>0$ is made.
--
--   Differences from the source:
--   - reading: the statement does not name ρ_XE → any CQ state ρ_XE (hypothesis IsCQState ρ); reason: Sections IV-V concern a CQ state ρ_XE throughout (p. 9), as Theorem 14 and Proposition 21 state explicitly
--   - encoding: CQ state ρ_XE = Σ_x p_X(x)|x⟩⟨x| ⊗ ρ_{E,x} on a finite alphabet X → blocks ρ x = p_X(x) ρ_{E,x} (each PSD, total trace 1) and the block-diagonal matrix cqOp ρ on X × E; reason: the same objects: p_X(x) = Tr ρ x and ρ_{E,x} = ρ x / p_X(x) recover the paper's data, and every (p_X, {ρ_{E,x}}) gives such blocks
--   - reading: O(log n) → ∃ C : ℝ, ∀ n ≥ 2, |ℓ_ε(ρ^{⊗n}) − nH − √(nV)Φ^{-1}(ε)| ≤ C log n (as two inequalities); reason: the remainder is O(log n) as n → ∞ for fixed ρ_XE and ε; with finitely many n ≥ 2 below any threshold (each ℓ_ε finite, log n > 0) an eventual bound and a bound for all n ≥ 2 are equivalent (BRIEF.json pitfalls)
--   - reading: 'with 2*-universal hashes being optimal among all choices of hash functions' → the same lower bound for ℓ^𝔉_ε(ρ^{⊗n}) (141) with 𝔉 the 2*-universal distributions; reason: the achievability half of the proof uses 2*-universal families (Theorem 14), so the expansion is attained within 𝔉 (BRIEF.json pitfalls)
--   - encoding: Φ^{-1}(ε) → inf{t | Φ(t) ≥ ε} with Φ the CDF of gaussianReal 0 1; reason: Φ is continuous and strictly increasing, so this is its inverse on (0, 1)
--   - encoding: ℓ_ε(ρ_XE) = max{log |Z| | 𝔼_f ‖ρ^f_ZE − 𝟙_Z/|Z| ⊗ ρ_E‖₊ ≤ ε} (22) → extractable ε ρ: supremum in EReal of log m over sizes m ≥ 1 with a feasible distribution on functions X → Fin m; reason: for ε < 1 the feasible sizes are bounded and include m = 1, so the supremum is the paper's maximum
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Corollary 24, p. 38

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_81.hex_75.Def_MeasSmoothPA_CondEntropy
import Definitions.hex_46.hex_d8.Def_MeasSmoothPA_PrivacyAmp

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Corollary 24** (Second-order expansion; Regula–Tomamichel, arXiv:2603.04493v5, Corollary 24,
p. 38). For any classical–quantum state `ρ_XE` and any `ε ∈ (0, 1)` (148):
`ℓ_ε(ρ_XE^{⊗n}) = n H(X|E)_ρ + √(n V(X|E)_ρ) Φ^{-1}(ε) + O(log n)`, with 2*-universal hashes being
optimal among all choices of hash functions.

The `O(log n)` term is a constant `C` (depending on `ρ_XE` and `ε`) with
`|ℓ_ε(ρ^{⊗n}) - n H - √(nV) Φ^{-1}(ε)| ≤ C log n` for every `n ≥ 2`; optimality of 2*-universal
hashes is the same lower bound for `ℓ^𝔉_ε(ρ^{⊗n})` with `𝔉` the 2*-universal families (141).
`H(X|E)_ρ = -D(ρ_XE‖𝟙_X ⊗ ρ_E)`, `V(X|E)_ρ = V(ρ_XE‖𝟙_X ⊗ ρ_E)`, `Φ^{-1}` the standard normal
quantile. -/
theorem corollary_24 {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsCQState ρ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      extractable ε (cqPow ρ n) ≤
          (((n : ℝ) * condEntVN (cqOp ρ) +
            Real.sqrt ((n : ℝ) * condVarVN (cqOp ρ)) * stdNormalQuantile ε +
            C * Real.log n : ℝ) : EReal) ∧
      (((n : ℝ) * condEntVN (cqOp ρ) +
            Real.sqrt ((n : ℝ) * condVarVN (cqOp ρ)) * stdNormalQuantile ε -
            C * Real.log n : ℝ) : EReal) ≤ extractable ε (cqPow ρ n) ∧
      (((n : ℝ) * condEntVN (cqOp ρ) +
            Real.sqrt ((n : ℝ) * condVarVN (cqOp ρ)) * stdNormalQuantile ε -
            C * Real.log n : ℝ) : EReal) ≤ extractableUniv ε (cqPow ρ n) := by sorry

end MeasSmoothPA
