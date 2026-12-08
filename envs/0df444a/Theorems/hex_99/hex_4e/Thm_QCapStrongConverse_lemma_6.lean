-- Prove2me | Theorems.hex_99.hex_4e.Thm_QCapStrongConverse_lemma_6
-- name    : QCapStrongConverse.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:59.683046+00:00
-- url     : https://prove2.me/theorems/994e9518-a496-514d-9072-427b800c76c2
-- title:
--   Lemma 6 — tilted state: minimax identity (34), unique strictly positive optimizers, exact marginals (36)
-- statement:
--   Let $\omega_{RBE}$ be a pure state with $\omega_B>0$ and $\omega_E>0$, and $0<s<1$. Then
--   $$2^{-s\tilde H^\uparrow_{1/(1-s)}(R|B)_\omega}=\min_{\sigma_B>0}\max_{\tau_E}\mathrm{Tr}[\omega_{BE}(\sigma_B^{-s}\otimes\tau_E^s)],\qquad(34)$$
--   both optimizations over density operators and both extrema attained. There is a unique strictly positive minimizer $\sigma^\star_B$, and for it the maximizer $\tau^\star_E$ is unique and strictly positive. The normalized tilted state
--   $$\zeta_{BE}=\frac{((\sigma^\star_B)^{-s/2}\otimes(\tau^\star_E)^{s/2})\,\omega_{BE}\,((\sigma^\star_B)^{-s/2}\otimes(\tau^\star_E)^{s/2})}{\mathrm{Tr}[\omega_{BE}((\sigma^\star_B)^{-s}\otimes(\tau^\star_E)^s)]}\qquad(35)$$
--   satisfies $\zeta_B=\sigma^\star_B$ and $\zeta_E=\tau^\star_E$ (36). In Lean the three parts are: (i) the identity (34) with the minimum attained at $\sigma^\star$ and the inner maximum at $\tau^\star$; (ii) uniqueness of both optimizers; (iii) the marginals (36), and the identification of $\zeta_{BE}$ with the mission-wide tilted state `tiltedState ω_BE s` used in Lemma 7, Lemma 12 and Theorem 3.
--
--   Differences from the source:
--   - encoding: 'min' and 'max' in (34) → the value at $(\sigma^\star,\tau^\star)$ together with minimality of $\sigma^\star$ for the inner maximum `tiltMax` and attainment of that maximum at $\tau^\star$; reason: attained extrema, as the lemma asserts
--   - encoding: the tilted state $\zeta_{BE}$ of (35) → `tiltForm ω_BE s σ⋆ τ⋆`, plus the clause `tiltedState ω_BE s = tiltForm ω_BE s σ⋆ τ⋆`; reason: the extra clause identifies the mission-wide definition (chosen from the unique optimizer pair) with (35); by the uniqueness in (ii) it adds no mathematical content
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Lemma 6, p. 9, Eqs. (34)-(36)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_17.hex_f2.Def_QCapStrongConverse_Tilted

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Lemma 6 (Tilted state).** arXiv:2609.08998v1, Lemma 6, p. 9, Eqs. (34)–(36).
Let `ω_RBE` be a pure state with `ω_B > 0` and `ω_E > 0`, and `0 < s < 1`. Writing
`ω_BE = Tr_R ω` and `f(σ, τ) = Tr[ω_BE(σ_B^{−s} ⊗ τ_E^{s})]`, there are density operators
`σ⋆ > 0`, `τ⋆ > 0` such that
(i) `2^{−s H̃↑_{1/(1−s)}(R|B)_ω} = min_{σ_B > 0} max_{τ_E} f(σ, τ)` (34), the minimum attained at
`σ⋆` and the inner maximum at `τ⋆`;
(ii) `σ⋆` is the unique strictly positive minimizer, and `τ⋆` the unique maximizer at `σ⋆`;
(iii) the tilted state `ζ_BE` (35) built from them has `ζ_B = σ⋆`, `ζ_E = τ⋆` (36), and it is the
mission's `tiltedState ω_BE s`. -/
theorem lemma_6 {R B E : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (ω : Matrix (R × (B × E)) (R × (B × E)) ℂ) (hω : IsPure ω)
    (hωB : (ptraceRight (ptraceLeft ω)).PosDef) (hωE : (ptraceLeft (ptraceLeft ω)).PosDef)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (σs : Matrix B B ℂ) (τs : Matrix E E ℂ), IsPosDefDensity σs ∧ IsPosDefDensity τs ∧
      -- (i) identity (34) with attained extrema
      (2 : ℝ) ^ (-s * condRenyiUp (1 / (1 - s)) (ptraceThird ω)) = tiltMax (ptraceLeft ω) s σs ∧
      (∀ σ : Matrix B B ℂ, IsPosDefDensity σ →
        tiltMax (ptraceLeft ω) s σs ≤ tiltMax (ptraceLeft ω) s σ) ∧
      tiltObj (ptraceLeft ω) s σs τs = tiltMax (ptraceLeft ω) s σs ∧
      -- (ii) uniqueness of the optimizers
      (∀ σ : Matrix B B ℂ, IsPosDefDensity σ →
        (∀ σ' : Matrix B B ℂ, IsPosDefDensity σ' →
          tiltMax (ptraceLeft ω) s σ ≤ tiltMax (ptraceLeft ω) s σ') → σ = σs) ∧
      (∀ τ : Matrix E E ℂ, IsDensity τ →
        tiltObj (ptraceLeft ω) s σs τ = tiltMax (ptraceLeft ω) s σs → τ = τs) ∧
      -- (iii) exact marginals (36) of the tilted state (35)
      ptraceRight (tiltForm (ptraceLeft ω) s σs τs) = σs ∧
      ptraceLeft (tiltForm (ptraceLeft ω) s σs τs) = τs ∧
      tiltedState (ptraceLeft ω) s = tiltForm (ptraceLeft ω) s σs τs := by sorry

end QCapStrongConverse
