-- Prove2me | Theorems.hex_a4.hex_aa.Thm_OpCharQT_theorem_18
-- name    : OpCharQT.theorem_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:02.293096+00:00
-- url     : https://prove2.me/theorems/a4aabaef-8ac6-5514-8503-cf5c9ebadf91
-- title:
--   Theorem 18: Condition 1 certifies a CHSH value $\ge2\sqrt2$, and $2\sqrt2$ is attained (corrected: App. IX B regularity of $G$)
-- statement:
--   Throughout, $(V_A, W)$ are finite-dimensional real spaces, $W=V_B^*$ being the space of Bob's unnormalized states; a bipartite state $\rho$ is recorded as $\hat\rho:V_A\to W$, $e\mapsto\rho(e\otimes\cdot)$, and Erwin's effects as $\hat\phi^{(r)}_\mu:W\to V_A$. The **standing hypotheses** are: $G$ is a GPT (Sec. I A) with the two regularity conditions of App. IX B ($D(2)$ closed, $1\otimes 1$ in the relative interior of $P(2)$); the instance lies in $G$ (Alice's and Bob's effects $e_s,f_t$ are effects of $G$, Erwin's effects form measurements, $\rho\in S(2)$); $G$ contains the GPT closure of the experiment's data; $\theta\in(0,\pi/4]$; and Condition 1 holds in the form of Eq. (8).
--
--   (a) Under the standing hypotheses the CHSH value of $G$ is at least $2\sqrt2$: there are a state $\omega\in S(2)$ and effects $e_0,e_1\in E_A(1)$, $f_0,f_1\in E_B(1)$ with
--   $$\big|\omega(A_0\otimes B_0+A_0\otimes B_1+A_1\otimes B_0-A_1\otimes B_1)\big|\ge2\sqrt2,\qquad A_i=2e_i-\mathbb 1,\ B_j=2f_j-\mathbb 1.$$
--
--   (b) The bound is achievable: for every $\theta\in(0,\pi/4]$ there are a GPT $G$ and an instance with angle $\theta$ satisfying all hypotheses of (a) (on four-dimensional local spaces) whose CHSH value is at most, hence exactly, $2\sqrt2$.
--
--   The certificate holds even if the CHSH value measured in the hierarchy is only $2+\varepsilon$.
--
--   Differences from the source:
--   - correction: S(2) is compact for every GPT (App. IX B lemma), used by the proof → hypothesis G.AppBRegular: D(2) is closed and 1 ⊗ 1 lies in the relative interior of P(2); reason: the App. IX B proof assumes both "by definition", but Sec. I A gives neither at n = 2; without them S(2) need not be compact (see the App. IX B lemma item for counterexamples); excluded: GPTs with a non-closed D(2) or a unit on the relative boundary of P(2)
--   - reading: the theory is (contains) the GPT closure of the experiment's states and effects, Algorithm 1 of [13] without symmetrization → hypothesis I.closure.Sub G, the closure being the least family of closed convex cones that contains the data and is closed under tensor products, partial contractions, entanglement swapping and dual swapping; reason: Algorithm 1 of [13] (arXiv:2405.13819v4, p. 4) checks exactly these closure properties of given cones; a construction that turns data into a GPT containing it (closed effect cones, Sec. I A) is the least family passing the checks
--   - reading: Condition 1 (correlation matrices conditioned on the outcomes) → Condition 1 in the unconditional form Eq. (8), Λ^(ζ)_µ ρ̂(A_ν)(B_α) = p(µ|ζ)(C^(ζ)_µ)_να; reason: the conditioned correlation is undefined when p(µ|ζ) = 0; Eq. (8) is the form all proofs use
--   - generalization: a GPT on one space V, both parties using P(1) ⊆ V and D(1) (Sec. I A) → separate local spaces and cones for Alice (effects in V_A) and Bob (states in W = V_B*, effects in W*); reason: Lemma 7 already restricts Alice and Bob to different spaces; the one-space GPT is the case W = V*, Bob's cones being the images of Alice's
--   - encoding: effect and state cones P(n), D(n) for every n → only the levels n = 1, 2, with bipartite states as maps ρ̂ : V_A → W and bipartite effects as maps ϕ̂ : W → V_A, paired by tr(ρ̂ϕ̂); reason: every object of the paper is bipartite (Sec. I A 1); (V_A ⊗ V_B)* ≅ Hom(V_A, V_B*) and V_B ⊗ V_A ≅ Hom(V_B*, V_A) canonically
--   - reading: "The CHSH value of any GPT … is bounded below by 2√2" → some state of S(2) and some ±1-valued observables give |CHSH| ≥ 2√2; reason: the CHSH value of a theory is the supremum of |CHSH| over S(2) and ±1-valued observables (Eq. (12) of [13]); the proof exhibits a state reaching 2√2
--   - reading: "This bound is achievable" → for every θ there is a GPT and an instance meeting all hypotheses of (a) with CHSH value ≤ 2√2; reason: the quantum realization satisfies Condition 1 and obeys Tsirelson's bound; the bound 2√2 can therefore not be improved
--   - reading: the remark that the statement holds for the parent GPT as well as for the effective one → stated for the parent GPT G; the effective GPT is covered by Corollary 20; reason: Corollary 20 gives the value 2√2 for the effective GPT
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Theorem 18, p. 11

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment

set_option autoImplicit false

namespace OpCharQT

/-- Theorem 18 (arXiv:2610.03694v2, p. 11). (a) The CHSH value of any GPT `G` containing an
instance of the experiment (with the GPT closure of its data) that satisfies Condition 1 is at
least `2√2`: some state of `S(2)` and some `±1`-valued observables give a CHSH expression of
absolute value `≥ 2√2`. (b) The bound is achievable: for every `θ ∈ (0, π/4]` there is a GPT and
an instance satisfying all hypotheses of (a) whose CHSH value is at most (hence exactly) `2√2`. -/
theorem theorem_18 :
    (∀ {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      (G : Theory VA W) (hG : G.IsGPT) (hreg : G.AppBRegular)
    (I : Instance VA W) (hI : I.InGPT G) (hcl : I.closure.Sub G)
    (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hC : I.Condition1),
      ∃ ω ∈ G.S2, ∃ e₀ ∈ G.EA, ∃ e₁ ∈ G.EA, ∃ f₀ ∈ G.EB, ∃ f₁ ∈ G.EB,
        2 * Real.sqrt 2 ≤ |G.chsh ω e₀ e₁ f₀ f₁|) ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 4 →
      ∃ (G : Theory (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)))
        (I : Instance (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))),
        I.θ = θ ∧ G.IsGPT ∧ G.AppBRegular ∧ I.InGPT G ∧ I.closure.Sub G ∧ I.Condition1 ∧
        ∀ ω ∈ G.S2, ∀ e₀ ∈ G.EA, ∀ e₁ ∈ G.EA, ∀ f₀ ∈ G.EB, ∀ f₁ ∈ G.EB,
          |G.chsh ω e₀ e₁ f₀ f₁| ≤ 2 * Real.sqrt 2 := by sorry

end OpCharQT
