-- Prove2me | Theorems.hex_b6.hex_0b.Thm_QCapStrongConverse_lemma_17
-- name    : QCapStrongConverse.lemma_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:43.841565+00:00
-- url     : https://prove2.me/theorems/b60b3bd1-b8c6-5d27-9917-c3e0e7b422d7
-- title:
--   Lemma 17 — universal pinching estimate (C10)
-- statement:
--   Choose a full-rank universal symmetric state $\sigma^u_{B^m}$ and let $\mathcal P_m$ be its pinching map; $v_m$ bounds the number of distinct eigenvalues of $\sigma^u_{B^m}$ and satisfies $\sigma_{B^m}\le v_m\sigma^u_{B^m}$ for every permutation-invariant state $\sigma_{B^m}$ ([28, Lemma 1]). For any state $\omega_{RB}$ set $\hat\omega_{R^mB^m}=(\mathrm{id}_{R^m}\otimes\mathcal P_m)(\omega^{\otimes m}_{RB})$ (C9). Then, for $0<s<1$ and $\alpha=1/(1-s)$,
--   $$\sup_{\tau:\,\mathrm{supp}\,\tau\subseteq\mathrm{supp}\,\hat\omega}\big[-sH(R^m|B^m)_\tau-D(\tau\|\hat\omega)\big]\ge-ms\tilde H^\uparrow_\alpha(R|B)_\omega-(1+s)\log v_m.\qquad(C10)$$
--   In Lean $m\ge1$, $\sigma^u$ is a positive definite, permutation-invariant density operator on $B^m$ and $v$ a real number with the two quoted properties.
--
--   Differences from the source:
--   - encoding: $D(\tau\|\omega)=\mathrm{Tr}[\tau(\log\tau-\log\omega)]$, $+\infty$ off support → `relEnt τ ω` (real, logarithms on the support) together with the hypothesis $\mathrm{supp}\,\tau\subseteq\mathrm{supp}\,\omega$; reason: the paper only evaluates $D(\tau\|\omega)$ under this support condition, where the two agree
--   - reading: the universal symmetric state of [28, Lemma 1] and its polynomial $v_m$ → hypotheses: $\sigma^u$ positive definite, trace one, permutation invariant; $v\in\mathbb R$ with (number of distinct eigenvalues of $\sigma^u$) $\le v$ and $v\sigma^u-\sigma\succeq0$ for every permutation-invariant state $\sigma$; reason: the existence statement is quoted from [28]; (C10) uses only these two properties, not the polynomial growth of $v_m$ (used later in Proposition 18)
--   - encoding: the pinching map of $\sigma^u$ → $\mathcal P(X)=\sum_{\lambda\in\mathrm{spec}\,\sigma^u}\Pi_\lambda X\Pi_\lambda$ with spectral projections $\Pi_\lambda$; $\omega^{\otimes m}$ on `(Fin m → R) × (Fin m → B)`; reason: standard definition; $R^mB^m$ grouping
--   - encoding: the supremum over $\tau$ → `sSup` of the set of values over density operators $\tau$ with $\mathrm{supp}\,\tau\subseteq\mathrm{supp}\,\hat\omega$; reason: nonempty ($\tau=\hat\omega$) and bounded above by $ms\log\dim R$
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Lemma 17, p. 24, Eqs. (C9)-(C10)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_17.hex_be.Def_QCapStrongConverse_Pinching

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Lemma 17 (Universal pinching estimate).** arXiv:2609.08998v1, Lemma 17, p. 24,
Eqs. (C9)–(C10). Let `m ≥ 1` and let `σ^u_{B^m}` be a full-rank permutation-invariant
(symmetric) density operator on `B^m` and `v_m` a number bounding the number of distinct
eigenvalues of `σ^u` and with `σ_{B^m} ≤ v_m σ^u_{B^m}` for every permutation-invariant state
`σ_{B^m}` (the properties quoted from [28, Lemma 1]); let `𝒫_m` be the pinching map of `σ^u`.
For any state `ω_RB`, with `ω̂_{R^mB^m} = (id_{R^m} ⊗ 𝒫_m)(ω^{⊗m}_{RB})` (C9), and for `0 < s < 1`,
`α = 1/(1 − s)`:
`sup_{τ : supp τ ⊆ supp ω̂} [−sH(R^m|B^m)_τ − D(τ‖ω̂)] ≥ −ms H̃↑_α(R|B)_ω − (1 + s) log v_m` (C10). -/
theorem lemma_17 {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (m : ℕ) (hm : 1 ≤ m) (σu : Matrix (Fin m → B) (Fin m → B) ℂ) (hσu : IsPosDefDensity σu)
    (hsym : IsPermInvariant σu) (v : ℝ) (hv : ((spectrum ℝ σu).ncard : ℝ) ≤ v)
    (hdom : ∀ σ : Matrix (Fin m → B) (Fin m → B) ℂ, IsDensity σ → IsPermInvariant σ →
      ((v : ℂ) • σu - σ).PosSemidef)
    (ω : Matrix (R × B) (R × B) ℂ) (hω : IsDensity ω) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    -(m : ℝ) * s * condRenyiUp (1 / (1 - s)) ω - (1 + s) * Real.logb 2 v ≤
      sSup {x : ℝ | ∃ τ : Matrix ((Fin m → R) × (Fin m → B)) ((Fin m → R) × (Fin m → B)) ℂ,
        IsDensity τ ∧ supp τ ≤ supp (pinchedPower σu ω) ∧
        x = -s * condEntropy τ - relEnt τ (pinchedPower σu ω)} := by sorry

end QCapStrongConverse
