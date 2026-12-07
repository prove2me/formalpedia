-- Prove2me | Theorems.hex_6a.hex_11.Thm_OpCharQT_theorem_13
-- name    : OpCharQT.theorem_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:55.504964+00:00
-- url     : https://prove2.me/theorems/6a117080-1a54-5f1e-976b-4d371f28a94c
-- title:
--   Theorem 13: $\varphi$ is a representation of $\mathbb Z_2^2$ with $\chi_\varphi\ge0$ and trivial multiplicity $1$ (corrected: App. IX B regularity of $G$)
-- statement:
--   Throughout, $(V_A, W)$ are finite-dimensional real spaces, $W=V_B^*$ being the space of Bob's unnormalized states; a bipartite state $\rho$ is recorded as $\hat\rho:V_A\to W$, $e\mapsto\rho(e\otimes\cdot)$, and Erwin's effects as $\hat\phi^{(r)}_\mu:W\to V_A$. The **standing hypotheses** are: $G$ is a GPT (Sec. I A) with the two regularity conditions of App. IX B ($D(2)$ closed, $1\otimes 1$ in the relative interior of $P(2)$); the instance lies in $G$ (Alice's and Bob's effects $e_s,f_t$ are effects of $G$, Erwin's effects form measurements, $\rho\in S(2)$); $G$ contains the GPT closure of the experiment's data; $\theta\in(0,\pi/4]$; and Condition 1 holds in the form of Eq. (8).
--
--   Assume moreover that $\hat\rho$ is invertible, and let $P$ be an idempotent of a minimal right ideal of $\bar S$. Then:
--
--   1. the normalized Haar measure of the compact group $\ker\vartheta\subseteq G_P$ exists, and $\bar\vartheta:G_P\to\mathbb Z_2^2$ is onto, so $G_P/\ker\vartheta\cong\mathbb Z_2^2$ (Eq. (11));
--   2. for the Haar measure $m$ and $\Pi_\varphi=\int_{\ker\vartheta}g\,dm(g)$: $\Pi_\varphi$ is a nonzero projection; $\varphi(\bar\vartheta(g)):=\Pi_\varphi g\Pi_\varphi$ is well defined on $G_P$; $\varphi(0)=\Pi_\varphi$ and $\varphi(\mu+\nu)=\varphi(\mu)\varphi(\nu)$, so $\varphi$ is a representation of $\mathbb Z_2^2$ on $\mathrm{img}\,\Pi_\varphi$;
--   3. its character is non-negative, $\mathrm{tr}\,\varphi(\mu)\ge0$ for every $\mu$;
--   4. the trivial representation has multiplicity $1$: the subspace fixed by every $\varphi(\mu)$ is one-dimensional.
--
--   With Lemma 15 and $\dim\varphi\ge4$ these properties make $\varphi$ the regular representation of $\mathbb Z_2^2$.
--
--   Differences from the source:
--   - correction: S(2) is compact for every GPT (App. IX B lemma), used by the proof → hypothesis G.AppBRegular: D(2) is closed and 1 ⊗ 1 lies in the relative interior of P(2); reason: the App. IX B proof assumes both "by definition", but Sec. I A gives neither at n = 2; without them S(2) need not be compact (see the App. IX B lemma item for counterexamples); excluded: GPTs with a non-closed D(2) or a unit on the relative boundary of P(2)
--   - reading: the theory is (contains) the GPT closure of the experiment's states and effects, Algorithm 1 of [13] without symmetrization → hypothesis I.closure.Sub G, the closure being the least family of closed convex cones that contains the data and is closed under tensor products, partial contractions, entanglement swapping and dual swapping; reason: Algorithm 1 of [13] (arXiv:2405.13819v4, p. 4) checks exactly these closure properties of given cones; a construction that turns data into a GPT containing it (closed effect cones, Sec. I A) is the least family passing the checks
--   - reading: Condition 1 (correlation matrices conditioned on the outcomes) → Condition 1 in the unconditional form Eq. (8), Λ^(ζ)_µ ρ̂(A_ν)(B_α) = p(µ|ζ)(C^(ζ)_µ)_να; reason: the conditioned correlation is undefined when p(µ|ζ) = 0; Eq. (8) is the form all proofs use
--   - reading: ρ̂ assumed invertible "without loss of generality" from Sec. III D on → hypothesis that ρ̂ is bijective; reason: standing assumption of the paper after Lemma 7; the reduction itself is the Lemma 7 item
--   - generalization: a GPT on one space V, both parties using P(1) ⊆ V and D(1) (Sec. I A) → separate local spaces and cones for Alice (effects in V_A) and Bob (states in W = V_B*, effects in W*); reason: Lemma 7 already restricts Alice and Bob to different spaces; the one-space GPT is the case W = V*, Bob's cones being the images of Alice's
--   - encoding: effect and state cones P(n), D(n) for every n → only the levels n = 1, 2, with bipartite states as maps ρ̂ : V_A → W and bipartite effects as maps ϕ̂ : W → V_A, paired by tr(ρ̂ϕ̂); reason: every object of the paper is bipartite (Sec. I A 1); (V_A ⊗ V_B)* ≅ Hom(V_A, V_B*) and V_B ⊗ V_A ≅ Hom(V_B*, V_A) canonically
--   - reading: one idempotent P of a minimal right ideal is fixed ("the final result will not depend on which one has been chosen") → the statement holds for every idempotent P of every minimal right ideal of S̄; reason: the paper's remark that the result does not depend on the choice
--   - encoding: m the (normalized) Haar measure on ker ϑ → any probability measure on End(W) that is concentrated on ker ϑ and invariant under left multiplication by every element of ker ϑ; reason: these properties characterize the unique normalized Haar measure of the compact group ker ϑ (identity P)
--   - encoding: the character of a map on img P (resp. img Π_φ) → the trace of the map on all of W; reason: the map equals P g P (resp. Π_φ g Π_φ) and so vanishes on a complement of the image; the two traces agree
--   - reading: "The map φ is a representation of the group ℤ₂²" → existence of the Haar measure, surjectivity of ϑ on G_P (Eq. (11)), Π_φ a nonzero projection, well-definedness of φ and the homomorphism property are stated; reason: these are the facts the paper asserts before and in the proof of the theorem; the multiplicity is the dimension of the invariant subspace
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Theorem 13, p. 8

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment
import Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup

set_option autoImplicit false

namespace OpCharQT

/-- Theorem 13 (arXiv:2610.03694v2, p. 8), with Eq. (11). Under the standing hypotheses, for every
idempotent `P` of a minimal right ideal of `S̄`: the normalized Haar measure of `ker ϑ ⊆ G_P`
exists; `ϑ : G_P → ℤ₂²` is onto (`G_P / ker ϑ ≅ ℤ₂²`); and for the Haar measure `m` and
`Π_φ = ∫ g dm(g)`: `Π_φ` is a nonzero projection, `φ(ϑ(g)) := Π_φ g Π_φ` is well defined on
`G_P`, `φ` is a representation of `ℤ₂²` on `img Π_φ` (`φ(0) = Π_φ`, `φ(μ + ν) = φ(μ)φ(ν)`),
(1) its character is non-negative, and (2) its invariant subspace is one-dimensional. -/
theorem theorem_13 {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (G : Theory VA W) (hG : G.IsGPT) (hreg : G.AppBRegular)
    (I : Instance VA W) (hI : I.InGPT G) (hcl : I.closure.Sub G)
    (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hC : I.Condition1)
    (hinv : Function.Bijective I.ρ) (P : W →L[ℝ] W) (hP : IsMinIdempotent I.Sbar P) :
    (∃ m : MeasureTheory.Measure (W →L[ℝ] W), Instance.IsHaarProb (I.kerTheta P) m) ∧
    (∀ μ : Z22, ∃ g ∈ GP I.Sbar P, I.thetaBar g = μ) ∧
    ∀ m : MeasureTheory.Measure (W →L[ℝ] W), Instance.IsHaarProb (I.kerTheta P) m →
      Instance.PiPhi m ≠ 0 ∧ Instance.PiPhi m * Instance.PiPhi m = Instance.PiPhi m ∧
      (∀ g ∈ GP I.Sbar P,
        Instance.PiPhi m * g * Instance.PiPhi m = I.phiRep P m (I.thetaBar g)) ∧
      I.phiRep P m 0 = Instance.PiPhi m ∧
      (∀ μ ν : Z22, I.phiRep P m (μ + ν) = I.phiRep P m μ * I.phiRep P m ν) ∧
      (∀ μ : Z22, 0 ≤ LinearMap.trace ℝ W (I.phiRep P m μ : W →ₗ[ℝ] W)) ∧
      Module.finrank ℝ
        ↥(⨅ μ : Z22, LinearMap.ker ((I.phiRep P m μ : W →ₗ[ℝ] W) - LinearMap.id) :
          Submodule ℝ W) = 1 := by sorry

end OpCharQT
