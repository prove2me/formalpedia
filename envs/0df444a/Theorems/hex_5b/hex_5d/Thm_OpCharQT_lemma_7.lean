-- Prove2me | Theorems.hex_5b.hex_5d.Thm_OpCharQT_lemma_7
-- name    : OpCharQT.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:45.015+00:00
-- url     : https://prove2.me/theorems/5b5d900b-36e4-5c5f-9655-53d1a52ab9f0
-- title:
--   Lemma 7: without loss of generality $\hat\rho$ is invertible
-- statement:
--   Let an instance of the experiment be given, with Alice's space $V_A$, Bob's state space $W=V_B^*$ and $\hat\rho:V_A\to W$. Let $U$ be any complement of $\ker\hat\rho$, $\pi:V_A\to U$ the projection along $\ker\hat\rho$, $\iota:\mathrm{img}\,\hat\rho\to W$ the inclusion and $\tilde\rho:U\to\mathrm{img}\,\hat\rho$ the restriction of $\hat\rho$. Then:
--
--   1. $\tilde\rho$ is a linear isomorphism and $\iota\tilde\rho\pi=\hat\rho$;
--   2. every loop correlation is unchanged by the restriction: for all $N\ge 1$ and all linear maps $\hat E_1,\dots,\hat E_N:W\to V_A$ (a loop of $T_N$ has $N+1\ge1$ factors),
--   $$\mathrm{tr}\big(\tilde\rho(\pi\hat E_1\iota)\cdots\tilde\rho(\pi\hat E_N\iota)\big)=\mathrm{tr}\big((\hat\rho\hat E_1)\cdots(\hat\rho\hat E_N)\big);$$
--   3. consequently the restricted instance ($\hat\rho\mapsto\tilde\rho$, $\hat\phi^{(r)}_\mu\mapsto\pi\hat\phi^{(r)}_\mu\iota$, Alice's effects $e\mapsto\pi e$, Bob's effects $f\mapsto f\circ\iota$) satisfies Condition 1 if and only if the original instance does.
--
--   This is the formal content of "without loss of generality, $\hat\rho$ can be assumed to be invertible", used from Lemma 8 on.
--
--   Differences from the source:
--   - reading: "Without loss of generality, the map ρ̂ can be assumed to be invertible" → (1) ρ̃ bijective and ιρ̃π = ρ̂, (2) the trace identity for all nonempty lists of maps, (3) the restricted instance satisfies Condition 1 iff the original does; reason: a "without loss of generality" claim has no formal meaning as written; this is the proof's "More precisely" sentence and its use for Condition 1
--   - reading: "A_ν ↦ A_ν ι, B_α ↦ π B_α" → Alice's effects e ↦ π e and Bob's effects f ↦ f ∘ ι; reason: π acts on V_A and ι on img ρ̂ ⊆ V_B*, so the letters in the proof are exchanged
--   - generalization: an instance in a GPT satisfying Condition 1 → any instance data; reason: statements (1) and (2) are linear algebra; (3) is an equivalence
--   - generalization: a GPT on one space V, both parties using P(1) ⊆ V and D(1) (Sec. I A) → separate local spaces and cones for Alice (effects in V_A) and Bob (states in W = V_B*, effects in W*); reason: Lemma 7 already restricts Alice and Bob to different spaces; the one-space GPT is the case W = V*, Bob's cones being the images of Alice's
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Lemma 7, p. 6

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment
import Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup

set_option autoImplicit false

namespace OpCharQT

/-- Lemma 7 (arXiv:2610.03694v2, pp. 6–7), formal content of "without loss of generality `ρ̂` is
invertible". For any complement `U` of `ker ρ̂`, with `π : V_A → U` the projection along
`ker ρ̂` and `ι : img ρ̂ → W` the inclusion:
1. `ρ̃ = ρ̂|_U : U → img ρ̂` is bijective and `ι ρ̃ π = ρ̂`;
2. every loop correlation is unchanged: `tr(ρ̃(πÊ₁ι) ⋯ ρ̃(πÊ_Nι)) = tr((ρ̂Ê₁) ⋯ (ρ̂Ê_N))` for all
   `N ≥ 1` and `Ê₁, …, Ê_N : W → V_A` (a loop of `T_N` has `N + 1 ≥ 1` factors);
3. hence the restricted instance satisfies Condition 1 iff the original one does. -/
theorem lemma_7 {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) :
    Function.Bijective (I.rhoTilde U) ∧
    (∀ v : VA, ((I.rhoTilde U (I.projU U hU v) : I.rangeρ) : W) = I.ρ v) ∧
    (∀ Es : List (W →L[ℝ] VA), Es ≠ [] →
      LinearMap.trace ℝ I.rangeρ
          (((Es.map fun E => (I.rhoTilde U).comp ((I.projU U hU).comp
              (E.comp I.rangeρ.subtypeL))).prod : I.rangeρ →L[ℝ] I.rangeρ) :
            I.rangeρ →ₗ[ℝ] I.rangeρ) =
        LinearMap.trace ℝ W (((Es.map fun E => I.ρ.comp E).prod : W →L[ℝ] W) : W →ₗ[ℝ] W)) ∧
    ((I.restrict U hU).Condition1 ↔ I.Condition1) := by sorry

end OpCharQT
