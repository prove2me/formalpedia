-- Prove2me | Theorems.hex_bd.hex_b2.Thm_SampMinEnt_corollary_6_19
-- name    : SampMinEnt.corollary_6_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:08.466974+00:00
-- url     : https://prove2.me/theorems/bdb2fcad-5fb9-523a-bbf0-ea890dd3bcd1
-- title:
--   Corollary 6.19 (main result (9)), p. 40 — $R^{\varepsilon'+\tau}_{\min}(X_S|SE)\ge R^\tau_{\min}(X^n|E)-3\xi-2\kappa\log\frac1\kappa$, $\varepsilon'=2\cdot2^{-\xi n\log|X|}+3\varepsilon^{1/4}$
-- statement:
--   Let $\rho_{X^nE}$ be a state classical on $X^n$, $|X|\ge2$, and $S$ independent of $X^nE$ with distribution an $(n,\xi,\varepsilon)$-sampler supported on subsets of size $r\ge1$, $\xi\in[0,1]$, with $\kappa=\frac n{|S|\log|X|}\le0.15$. Then for all $\tau\ge0$
--   $$R^{\varepsilon'+\tau}_{\min}(X_S|SE)_\rho\ge R^\tau_{\min}(X^n|E)_\rho-3\xi-2\kappa\log\frac1\kappa,\qquad\varepsilon'=2\cdot2^{-\xi n\log|X|}+3\varepsilon^{1/4}.$$
--   Here $\rho_{X_SSE}=\sum_sP_S(s)|s\rangle\langle s|\otimes\rho_{X_sE}$, $X_S\in X^{|S|}$, and the rates divide by $H_0(X_S)=|S|\log|X|$ and $H_0(X^n)=n\log|X|$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: P_S completely supported on subsets of the same size (Definition 2.1), |S| entering as a number → a fixed size r ≥ 1 as a parameter of the sampler predicate, |S| written r; reason: Definition 2.1's convention; r ≥ 1 makes 1/|S| and κ finite
--   - encoding: ξ ∈ [0,1] in Definition 6.14 (and Lemma 2.2) → hypothesis ξ ∈ [0,1]; reason: the domain of the sampler parameter
--   - encoding: log|X| as a divisor → hypothesis 2 ≤ |X|; reason: log|X| > 0 exactly when |X| ≥ 2; Lean's x/0 = 0 would otherwise change the claim
--   - encoding: S independent of X^nE → the state ρ_{X_S S E} = Σ_s P_S(s)|s⟩⟨s| ⊗ ρ_{X_s E} (sampledState); reason: the joint state of an independent subset
--   - encoding: X_S, the concatenation of the blocks → X^r indexed by Fin r, blocks in increasing order of i ∈ S; reason: one register for all subsets of size r
--   - encoding: R^ε_min = H^ε_min/H_0(A) → H^ε_min · (H_0(A))⁻¹ in EReal with H_0(A) = log card A; reason: +∞ stays +∞; same instances
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Corollary 6.19, p. 40 (PDF 40)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_1a.hex_59.Def_SampMinEnt_Samplers
import Definitions.hex_15.hex_25.Def_SampMinEnt_Blocks

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Corollary 6.19, p. 40: "Let ρ_{X^nE} be a quantum state as in
Theorem 6.18 and let S be a (n, ξ, ε)-sampler. Assume that κ = n/(|S| log|X|) ≤ 0.15. Then
R^{ε′+τ}_min(X_S|SE)_ρ ≥ R^τ_min(X^n|E)_ρ − 3ξ − 2κ log 1/κ with ε′ = 2·2^{−ξn log|X|} + 3ε^{1/4} for
all τ ≥ 0." This is the paper's main result (9), p. 8.
Same encodings as Theorem 6.18; `ξ ∈ [0, 1]` (Lemma 2.2, Definition 6.14); every `ε ≥ 0` as
printed (`ε ≥ 0` is implied by the sampler property).
-/

namespace SampMinEnt

/-- Corollary 6.19 (the main result (9)): samplers preserve the smooth min-entropy rate. -/
theorem corollary_6_19 {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {n : ℕ} (hX : 2 ≤ Fintype.card X) (ρ : Matrix ((Fin n → X) × E) ((Fin n → X) × E) ℂ)
    (hρ : IsDensity ρ) (hcl : IsClassicalOn ρ) (r : ℕ) (hr : 1 ≤ r) (ξ ε : ℝ)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (P : Finset (Fin n) → ℝ) (hP : IsSampler n r ξ ε P)
    (hκ : (n : ℝ) / (r * Real.logb 2 (Fintype.card X)) ≤ 0.15) (τ : ℝ) (hτ : 0 ≤ τ) :
    let κ : ℝ := n / (r * Real.logb 2 (Fintype.card X))
    let ε' : ℝ := 2 * (2 : ℝ) ^ (-(ξ * n * Real.logb 2 (Fintype.card X))) + 3 * ε ^ ((1 : ℝ) / 4)
    Rmin τ ρ - ((3 * ξ + 2 * κ * Real.logb 2 (1 / κ) : ℝ) : EReal) ≤
      Rmin (ε' + τ) (sampledState P r ρ) := by sorry

end SampMinEnt
