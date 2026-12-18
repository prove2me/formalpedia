-- Prove2me | Theorems.hex_96.hex_45.Thm_SelectionBiasReg_lemma_5_6
-- name    : SelectionBiasReg.lemma_5_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:04.35039+00:00
-- url     : https://prove2.me/theorems/9645f7c4-3c3f-5451-ba10-0f406d0464d4
-- title:
--   Lemma 5.6 — every DNV instance embeds in Definition 4 inside $\Theta_{DNV}$
-- statement:
--   Take an instance of Definition 8 that satisfies Assumption 2, with $\xi\perp X$ and $\xi$ having a density $q$. Let $s^\star$ be a measurable version of $\Pr(D=1\mid X=x,Y^\star=y)$. Then $(f^\star,s^\star,D_X,Q^\star)\in\Theta_{DNV}$, and the law of $(X,Y^\star$ if $D=1$ else $\emptyset)$ is $C_{f^\star,s^\star,D_X,Q^\star}$.
--
--   Differences from the source:
--   - reading: $s^\star(x,y):=\Pr(D=1\mid X=x,Y^\star=y)$ is a measurable version → the conclusion for every measurable $[0,1]$-valued version; reason: the strongest reading; it holds for all versions
--   - encoding: Assumption 2 for the instance → `DNVConditions` on versions $p$ of $\Pr(D=1\mid X)$ and $m$ of $E[Y^\star\mid X,D=1]$; reason: conditional quantities are defined up to a.e. equality
--   - encoding: ``corresponds to an instance of Definition 4'' → equality of laws with the censored law of Definition 4; reason: the meaning of the embedding
--   - encoding: outcome space $\mathbb R\cup\{\emptyset\}$ → `Option ℝ` (`none` $=\emptyset$); reason: Lean convention; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Lemma 5.6, p. 33

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a8.hex_b3.Def_SelectionBiasReg_DNV

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Lemma 5.6 (Embedding)** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Lemma 5.6,
p. 33). Every instance of the model in Definition 8 satisfying Assumption 2 with `ξ ⊥ X` and `ξ`
having a density corresponds to an instance of Definition 4 with `(f⋆, s⋆, D_X, Q⋆) ∈ Θ_DNV`, where
`Q⋆` is the law of `ξ` and `s⋆(x, y) := Pr(D = 1 | X = x, Y⋆ = y)` is a measurable version.

**Formalization Note.** An instance is a probability space with covariates `X`, disturbance `ξ`
(`ξ ⊥ X`, law with Lebesgue density `q`), latent outcome `Y⋆ = f⋆(X) + ξ` and an arbitrary
selection event `{D = 1}`; Assumption 2 is imposed on the instance through versions `p` of
`Pr(D = 1 | X = x)` and `m` of `E[Y⋆ | X = x, D = 1]` (`DNVConditions`, which also contains
Definition 8's `f⋆(w, z) = g⋆(w)`). The conclusion holds for every measurable `[0, 1]`-valued
version `s⋆`: the tuple lies in `Θ_DNV` and the law of `(X, Y⋆ if D = 1 else ∅)` is the censored law
`C_{f⋆, s⋆, D_X, Q⋆}` of Definition 4. -/
theorem lemma_5_6 {k : ℕ} (Xs : Set (DNVSpace k)) (x₀ : DNVSpace k) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → DNVSpace k)
    (ξ : Ω → ℝ) (Dsel : Set Ω) (f : DNVSpace k → ℝ) (q : ℝ → ℝ) (p m : DNVSpace k → ℝ)
    (hX : Measurable X) (hξ : Measurable ξ) (hDsel : MeasurableSet Dsel) (hq : IsProbDensity q)
    (hlaw : P.map ξ = noiseLaw q) (hind : IndepFun X ξ P)
    (hp : IsCondProbVersion P Dsel X p)
    (hm : IsCondMeanVersion P Dsel X (fun ω => f (X ω) + ξ ω) p m)
    (hA2 : DNVConditions Xs x₀ (P.map X) f p m)
    (s : DNVSpace k → ℝ → ℝ) (hs : IsSelector s)
    (hsv : IsCondProbVersion P Dsel (fun ω => (X ω, f (X ω) + ξ ω)) (fun v => s v.1 v.2)) :
    (⟨f, s, P.map X, q⟩ : Tuple (DNVSpace k)) ∈ thetaDNV Xs x₀ ∧
      P.map (censorOn Dsel X (fun ω => f (X ω) + ξ ω)) = censoredLaw f s (P.map X) (noiseLaw q) := by sorry

end SelectionBiasReg
