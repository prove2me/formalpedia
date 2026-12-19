-- Prove2me | Theorems.hex_b3.hex_7d.Thm_InventoryExperimentBias_lemma_4
-- name    : InventoryExperimentBias.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:23:37.6135+00:00
-- url     : https://prove2.me/theorems/b37d6044-9c8b-5d52-9235-c5cb1fe74bc2
-- title:
--   Lemma 4 — Scenario 2 affine-response verification
-- statement:
--   If $\eta>0$ satisfies conditions (26)-(28), then for every finite system $N>0$ and assignment matrix, and for (almost) every realization with $|\epsilon_{k,s}(w)|\le\eta$ for all items $k\le N$, periods $s$ and arms $w$: in every period $0\le\hat\lambda^{(N)}_t\le\bar\lambda^{(N)}_t(\eta)<m_n$ for all $n$; every estimated lower support $\mu_{n,t}+\epsilon_{n,t}(W_{n,t})-\alpha_{n,t}$ is nonnegative; the implemented base stocks satisfy the no-overshoot inequality $\hat S_{n,t}-\hat S_{n,t+1}\le\mu_{n,t}-\alpha_{n,t}$; and every implemented base stock equals its affine response $\mu_{n,t}+\epsilon_{n,t}(W_{n,t})+\alpha_{n,t}(2(u_n-v_n\hat\lambda^{(N)}_t)-1)$.
--
--   Differences from the source:
--   - reading: forecast-error realization satisfying |ε_{n,t}(w)| ≤ η → |ε_{k,s}(w)| ≤ η for every item k < N, every period s and both arms; reason: the proof (PDF pp. 38-39) argues by induction over all periods that the inventory lower bound never binds, which uses the bound in every period; a bound in period t alone does not control the opening inventory I_{n,t}
--   - encoding: every such realization → almost every such realization, for the multiplier, no-overshoot and affine-response clauses; reason: the induction uses D_{n,t} ≥ μ_{n,t} − α_{n,t}, which the uniform law gives only almost surely (as in Lemma 3)
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Lemma 4, pp. 37-38

import Definitions.hex_a3.hex_28.Def_InventoryExperimentBias_ScenarioTwoAffine

open MeasureTheory

namespace InventoryExperimentBias

universe u

/-- Lemma 4: conditions (26)--(28) uniformly give the multiplier envelope, nonnegative supports,
no overshoot and the affine response on the bounded-error class. A realization is in the
bounded-error class when `|ε_{k,s}(w)| ≤ η` for every item `k`, period `s` and arm `w`; the
claims about implemented quantities hold for almost every such realization (demand in its
uniform support). -/
theorem lemma_4 {T : ℕ} (hT : 0 < T) {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D) (eta : ℝ)
    (henv : EnvelopeConditions D eta) :
    (∀ (N : ℕ), 0 < N → ∀ (W : Assignment N T), ∀ᵐ omega ∂D.P,
      (∀ (k : Fin N) (s : Fin T) (w : Bool), |S.error w k.val s omega| ≤ eta) →
      ∀ t : Fin T,
      0 ≤ S.predictiveMultiplier N W t omega ∧
      S.predictiveMultiplier N W t omega ≤ envelopeMultiplier D N t eta ∧
      (∀ n : Fin N, envelopeMultiplier D N t eta < (finiteSystem D N).margin n)) ∧
    (∀ (N : ℕ), 0 < N → ∀ (W : Assignment N T) (n : Fin N) (t : Fin T) omega,
      (∀ (k : Fin N) (s : Fin T) (w : Bool), |S.error w k.val s omega| ≤ eta) →
      0 ≤ D.trueMean n.val t + S.error (W n t) n.val t omega - D.range n.val t) ∧
    (∀ (N : ℕ), 0 < N → ∀ (W : Assignment N T), ∀ᵐ omega ∂D.P,
      (∀ (k : Fin N) (s : Fin T) (w : Bool), |S.error w k.val s omega| ≤ eta) →
      ∀ (n : Fin N) (t : Fin T) (hnext : t.val + 1 < T),
      S.predictiveStock N W n t omega -
        S.predictiveStock N W n ⟨t.val + 1, hnext⟩ omega ≤
          D.trueMean n.val t - D.range n.val t) ∧
    ∀ (N : ℕ), 0 < N → ∀ (W : Assignment N T), ∀ᵐ omega ∂D.P,
      (∀ (k : Fin N) (s : Fin T) (w : Bool), |S.error w k.val s omega| ≤ eta) →
      ∀ (n : Fin N) (t : Fin T),
      S.predictiveStock N W n t omega =
        D.trueMean n.val t + S.error (W n t) n.val t omega + D.range n.val t *
          (2 * ((finiteSystem D N).criticalRatio n -
            (finiteSystem D N).inverseTotalMargin n * S.predictiveMultiplier N W t omega) - 1) := by sorry

end InventoryExperimentBias
