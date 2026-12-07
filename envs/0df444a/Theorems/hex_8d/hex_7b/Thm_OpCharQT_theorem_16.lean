-- Prove2me | Theorems.hex_8d.hex_7b.Thm_OpCharQT_theorem_16
-- name    : OpCharQT.theorem_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:58.605645+00:00
-- url     : https://prove2.me/theorems/8d7b2ecb-c44b-5719-a504-75b31e514bcc
-- title:
--   Theorem 16: multiplicative correlations on the effective GPT (corrected: App. IX B regularity of $G$)
-- statement:
--   Throughout, $(V_A, W)$ are finite-dimensional real spaces, $W=V_B^*$ being the space of Bob's unnormalized states; a bipartite state $\rho$ is recorded as $\hat\rho:V_A\to W$, $e\mapsto\rho(e\otimes\cdot)$, and Erwin's effects as $\hat\phi^{(r)}_\mu:W\to V_A$. The **standing hypotheses** are: $G$ is a GPT (Sec. I A) with the two regularity conditions of App. IX B ($D(2)$ closed, $1\otimes 1$ in the relative interior of $P(2)$); the instance lies in $G$ (Alice's and Bob's effects $e_s,f_t$ are effects of $G$, Erwin's effects form measurements, $\rho\in S(2)$); $G$ contains the GPT closure of the experiment's data; $\theta\in(0,\pi/4]$; and Condition 1 holds in the form of Eq. (8).
--
--   Under the hypotheses of Theorem 14, write $\hat\varrho=\Pi_\varphi\hat\rho\Pi_\pi$, $\hat\Phi^{(r)}_\mu=\Pi_\pi\hat\phi^{(r)}_\mu\Pi_\varphi$, $A_\nu\equiv\Pi_\pi A_\nu$, $B_\alpha\equiv\Pi_\varphi^tB_\alpha$, and $\mathcal O^{(r)}_\mu=\hat\varrho\hat\Phi^{(r)}_\mu/p(\mu|r)$ for the normalized effective teleportation maps. Then for every $N\in\mathbb N$, $\vec r\in\mathbb Z_3^N$ and $\vec\mu\in(\mathbb Z_2^2)^N$,
--   $$\big(\mathcal O^{(r_N)}_{\mu_N}\cdots\mathcal O^{(r_1)}_{\mu_1}\big)\hat\varrho(A_\nu)(B_\alpha)=\big(O^{(r_1)}_{\mu_1}\cdots O^{(r_N)}_{\mu_N}\,C^{(0)}_{00}\big)_{\nu\alpha},$$
--   where $O^{(r)}_\mu=C^{(r)}_\mu C^{(0)}_{00}=K_\mu M^{(r)}M^{(0)}$.
--
--   Correlations after arbitrary sequences of settings, never tested in the hierarchy, are thus determined by matrix products; this is what lets the whole qubit symmetry group appear as teleportation maps.
--
--   Differences from the source:
--   - correction: S(2) is compact for every GPT (App. IX B lemma), used by the proof → hypothesis G.AppBRegular: D(2) is closed and 1 ⊗ 1 lies in the relative interior of P(2); reason: the App. IX B proof assumes both "by definition", but Sec. I A gives neither at n = 2; without them S(2) need not be compact (see the App. IX B lemma item for counterexamples); excluded: GPTs with a non-closed D(2) or a unit on the relative boundary of P(2)
--   - reading: the theory is (contains) the GPT closure of the experiment's states and effects, Algorithm 1 of [13] without symmetrization → hypothesis I.closure.Sub G, the closure being the least family of closed convex cones that contains the data and is closed under tensor products, partial contractions, entanglement swapping and dual swapping; reason: Algorithm 1 of [13] (arXiv:2405.13819v4, p. 4) checks exactly these closure properties of given cones; a construction that turns data into a GPT containing it (closed effect cones, Sec. I A) is the least family passing the checks
--   - reading: Condition 1 (correlation matrices conditioned on the outcomes) → Condition 1 in the unconditional form Eq. (8), Λ^(ζ)_µ ρ̂(A_ν)(B_α) = p(µ|ζ)(C^(ζ)_µ)_να; reason: the conditioned correlation is undefined when p(µ|ζ) = 0; Eq. (8) is the form all proofs use
--   - reading: ρ̂ assumed invertible "without loss of generality", Π_π := ρ̂^{-1} Π_φ ρ̂ → a two-sided inverse ρinv of ρ̂ is given, Π_π := ρinv Π_φ ρ̂; reason: standing assumption of the paper after Lemma 7; the inverse is unique when it exists
--   - generalization: a GPT on one space V, both parties using P(1) ⊆ V and D(1) (Sec. I A) → separate local spaces and cones for Alice (effects in V_A) and Bob (states in W = V_B*, effects in W*); reason: Lemma 7 already restricts Alice and Bob to different spaces; the one-space GPT is the case W = V*, Bob's cones being the images of Alice's
--   - encoding: effect and state cones P(n), D(n) for every n → only the levels n = 1, 2, with bipartite states as maps ρ̂ : V_A → W and bipartite effects as maps ϕ̂ : W → V_A, paired by tr(ρ̂ϕ̂); reason: every object of the paper is bipartite (Sec. I A 1); (V_A ⊗ V_B)* ≅ Hom(V_A, V_B*) and V_B ⊗ V_A ≅ Hom(V_B*, V_A) canonically
--   - reading: one idempotent P of a minimal right ideal is fixed ("the final result will not depend on which one has been chosen") → the statement holds for every idempotent P of every minimal right ideal of S̄; reason: the paper's remark that the result does not depend on the choice
--   - encoding: m the (normalized) Haar measure on ker ϑ → any probability measure on End(W) that is concentrated on ker ϑ and invariant under left multiplication by every element of ker ϑ; reason: these properties characterize the unique normalized Haar measure of the compact group ker ϑ (identity P)
--   - encoding: the matrix O^(r)_µ of the map Ô^(r)_µ = Ĉ^(r)_µ Ĉ^(0)_00 in the basis A_ν → the explicit matrix C^(r)_µ C^(0)_00 = K_µ M^(r) M^(0); reason: by the definition of Ĉ the matrix of Ĉ^(r)_µ in the basis A_ν is C^(r)_µ (p. 10-11)
--   - reading: script 𝒪 (maps, rightmost first) and roman O (matrices, leftmost first) distinguished only typographically → maps composed with the first entry acting first; matrices multiplied with the first entry leftmost; reason: the proof's two-step computation fixes these orders
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Theorem 16, p. 11

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment
import Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup

set_option autoImplicit false

namespace OpCharQT

/-- Theorem 16 (arXiv:2610.03694v2, p. 11). Under the hypotheses of Theorem 14, on the effective
objects (`ϱ̂ = Π_φ ρ̂ Π_π`, `Φ̂⁽ʳ⁾_μ = Π_π ϕ̂⁽ʳ⁾_μ Π_φ`, `A_ν`, `B_α` restricted), with
`𝒪⁽ʳ⁾_μ := ϱ̂ Φ̂⁽ʳ⁾_μ / p(μ|r)`: for every `N`, `r⃗ ∈ ℤ₃^N` and `μ⃗ ∈ (ℤ₂²)^N`,
`(𝒪^{(r_N)}_{μ_N} ⋯ 𝒪^{(r_1)}_{μ_1}) ϱ̂(A_ν)(B_α) = (O^{(r_1)}_{μ_1} ⋯ O^{(r_N)}_{μ_N} C⁽⁰⁾₀₀)_{να}`,
where `O⁽ʳ⁾_μ = C⁽ʳ⁾_μ C⁽⁰⁾₀₀ = K_μ M⁽ʳ⁾ M⁽⁰⁾`. -/
theorem theorem_16 {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (G : Theory VA W) (hG : G.IsGPT) (hreg : G.AppBRegular)
    (I : Instance VA W) (hI : I.InGPT G) (hcl : I.closure.Sub G)
    (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hC : I.Condition1)
    (ρinv : W →L[ℝ] VA)
    (hρinv : I.ρ.comp ρinv = ContinuousLinearMap.id ℝ W ∧
      ρinv.comp I.ρ = ContinuousLinearMap.id ℝ VA)
    (P : W →L[ℝ] W) (hP : IsMinIdempotent I.Sbar P)
    (m : MeasureTheory.Measure (W →L[ℝ] W)) (hm : Instance.IsHaarProb (I.kerTheta P) m)
    (l : List (Fin 3 × Z22)) (ν α : Fin 4) :
    (I.effective ρinv m).B α
        ((I.effective ρinv m).normProd l ((I.effective ρinv m).ρ ((I.effective ρinv m).A ν))) =
      (OmatList I.θ l * C I.θ 0 0) ν α := by sorry

end OpCharQT
