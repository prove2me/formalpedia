-- Prove2me | Theorems.hex_b3.hex_43.Thm_StratAnalogMech_proposition_1
-- name    : StratAnalogMech.proposition_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:02.660893+00:00
-- url     : https://prove2.me/theorems/b3432f19-0fa7-5a49-989d-579bd0bc4ed3
-- title:
--   Proposition 1 — valid analogy sets are exactly those represented by positive affine payoff maps
-- statement:
--   An analogy set $\mathcal L\subseteq\mathfrak L$ is valid if and only if there are maps $\ell^j_{(X,t_j)\to(X',t'_j)}:\mathbb R\to\mathbb R$, one for every agent $j$, every two mechanisms $X,X'$ and every two types $t_j,t'_j$, such that each is positive affine ($z\mapsto\kappa z+c$ with $\kappa>0$), $\ell^j_{(X',t'_j)\to(X,t_j)}=(\ell^j_{(X,t_j)\to(X',t'_j)})^{-1}$ (1), and every analogy $(X,t_j,A)\Leftrightarrow_j(X',t'_j,A')\in\mathcal L$ satisfies $U^{X'}_j[t'_j,A']=\ell^j_{(X,t_j)\to(X',t'_j)}(U^X_j[t_j,A])$.
--
--   Differences from the source:
--   - generalization: I finite and nonempty; outcome, type and action spaces standard Borel; utilities measurable (footnote 2) → I any finite type; arbitrary measurable spaces; each u_i(t_i, ·) measurable in the outcome; reason: the statement and its proof use only measurability in the outcome, and for I empty both sides hold trivially; every environment and mechanism of the paper is an instance, so the Lean statement specializes to the source
--   - reading: attention restricted to payoff situations and mixtures with finite expected utility (footnote 2) → FiniteEU (inner integral exists a.e., outer integrand integrable) is required of every payoff situation in comparisons, analogies, equilibria and dominance; deviations with infinite expected utility are not compared; reason: footnote 2 restricts the model to finite expected utilities; the Bochner integral's junk value 0 never enters a comparison
--   - encoding: mixtures over an arbitrary probability space (S, μ) in Definition 4(ii) → S : Type with a σ-algebra, μ a probability measure, s ↦ A^s measurable into the Giry space, ∫_S A^s dμ = μ.bind A; reason: a mixture depends only on the image of μ on Δ(A) × Δ(A'), which lives on a Type-0 space; no instance is lost
--   - encoding: 'every two mechanisms' X = (A, Φ) of the environment → Mechanism E, a bundled structure with action types in Type and a Markov outcome kernel; reason: analogies and comparisons range over all mechanisms of the environment, which needs one type of mechanisms
--   - encoding: for every j, X, X', t_j, t'_j there exists a positive affine ℓ with (1) → ∃ one family ℓ j X t X' t' : ℝ → ℝ, each z ↦ κz + c with κ > 0, with (1) as left- and right-inverse identities; reason: choice turns the per-pair existence into one family; (1) relates the chosen maps of a pair and its reverse
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Proposition 1, p. 11

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
import Definitions.hex_97.hex_5f.Def_StratAnalogMech_Knowledge

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-- **Proposition 1** (Feffer and Tokarski, Strategically Analogous Mechanisms,
arXiv:2605.12802v2, Proposition 1, p. 11). An analogy set `L` is valid if and only if, for every
agent `j`, every two mechanisms `X, X'` and every two types `t_j, t'_j`, there is a positive affine
function `ℓ^j_{(X,t_j)→(X',t'_j)} : ℝ → ℝ` such that
`ℓ^j_{(X',t'_j)→(X,t_j)} = (ℓ^j_{(X,t_j)→(X',t'_j)})⁻¹` (1) and, for all `A ∈ Δ(A)`,
`A' ∈ Δ(A')`, `((X,t_j,A) ⇔_j (X',t'_j,A')) ∈ L ⟹ U^{X'}_j[t'_j,A'] = ℓ^j_{(X,t_j)→(X',t'_j)}(U^X_j[t_j,A])`.

**Formalization Note.** The maps are one family `ℓ j X t X' t'` indexed by every ordered pair
of (mechanism, type) for the same agent, including `X = X'` and `t = t'`; "positive affine" is
`z ↦ κ z + c` with `κ > 0`; (1) is stated as the two inverse identities. -/
theorem proposition_1 {I : Type} [Fintype I] [DecidableEq I] {Y : Type} [MeasurableSpace Y]
    {T : I → Type} [∀ i, MeasurableSpace (T i)] {E : Environment I Y T}
    (L : Set (Analogy E)) :
    IsValid L ↔
      ∃ ℓ : ∀ j : I, Mechanism E → T j → Mechanism E → T j → ℝ → ℝ,
        (∀ (j : I) (X : Mechanism E) (t : T j) (X' : Mechanism E) (t' : T j),
          ∃ κ c : ℝ, 0 < κ ∧ ∀ z, ℓ j X t X' t' z = κ * z + c) ∧
        (∀ (j : I) (X : Mechanism E) (t : T j) (X' : Mechanism E) (t' : T j),
          Function.LeftInverse (ℓ j X' t' X t) (ℓ j X t X' t') ∧
            Function.RightInverse (ℓ j X' t' X t) (ℓ j X t X' t')) ∧
        ∀ a ∈ L, EU E a.X' a.j a.t' a.A' = ℓ a.j a.X a.t a.X' a.t' (EU E a.X a.j a.t a.A) := by sorry

end StratAnalogMech
