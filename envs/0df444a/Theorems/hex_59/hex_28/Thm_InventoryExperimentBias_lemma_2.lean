-- Prove2me | Theorems.hex_59.hex_28.Thm_InventoryExperimentBias_lemma_2
-- name    : InventoryExperimentBias.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:10:28.662093+00:00
-- url     : https://prove2.me/theorems/5928dbc7-dc71-508c-9d4a-c4edf936d229
-- title:
--   Lemma 2 — mean-field multiplier and base-stock convergence
-- statement:
--   For each fixed period, the predictive multiplier converges almost surely and in $L^1$ to $\lambda_t^*$, and each fixed item's base stock converges almost surely to $X_{n,t}(W_{n,t})$. The same almost-sure, $L^1$, and base-stock statements hold for every deterministic assignment sequence, including global treatment and control.
--
--   Differences from the source: none.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Lemma 2, pp. 13-14

import Definitions.hex_a3.hex_28.Def_InventoryExperimentBias_ScenarioTwoAffine

open MeasureTheory Filter Topology

namespace InventoryExperimentBias

universe u

/-- Lemma 2: a.s. and L1 multiplier convergence, a.s. base-stock convergence, and the complete
deterministic-assignment extension. -/
theorem lemma_2 {T : ℕ} (hT : 0 < T) {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D)
    (hScenario : ScenarioTwo S) (hA1 : MeanFieldAssumptionOne S)
    (hA3 : AssumptionThree S) (hA4 : AssumptionFour S) (hA5 : AssumptionFive D)
    (A6 : AssumptionSix D) (A7 : AssumptionSeven D) (hA8 : AssumptionEight A6 A7) :
    ∀ t,
      (∀ᵐ omega ∂D.P,
        Tendsto (fun N => randomMultiplier S N t omega) atTop (𝓝 (lambdaStar A6 A7 t))) ∧
      Tendsto (fun N => ∫ omega, |randomMultiplier S N t omega - lambdaStar A6 A7 t| ∂D.P)
        atTop (𝓝 0) ∧
      (∀ n, ∀ᵐ omega ∂D.P,
        Tendsto (fun N => randomStock S N n t omega -
          limitStock S A6 A7 n t
            (if hn : n < N then (S.assignment N omega) ⟨n, hn⟩ t else false) omega)
          atTop (𝓝 0)) ∧
      ∀ A : (N : ℕ) → Assignment N T,
        (∀ᵐ omega ∂D.P,
          Tendsto (fun N => deterministicMultiplier S A N t omega) atTop (𝓝 (lambdaStar A6 A7 t))) ∧
        Tendsto (fun N => ∫ omega,
          |deterministicMultiplier S A N t omega - lambdaStar A6 A7 t| ∂D.P) atTop (𝓝 0) ∧
        ∀ n, ∀ᵐ omega ∂D.P,
          Tendsto (fun N => deterministicStock S A N n t omega -
            limitStock S A6 A7 n t (if hn : n < N then (A N) ⟨n, hn⟩ t else false) omega)
            atTop (𝓝 0) := by sorry

end InventoryExperimentBias
