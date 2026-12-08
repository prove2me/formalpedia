-- Prove2me | Theorems.hex_bb.hex_ee.Thm_WeldedTreeHard_proposition_4_28
-- name    : WeldedTreeHard.proposition_4_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:56.373955+00:00
-- url     : https://prove2.me/theorems/bbee5823-13a4-5ddc-a8f0-87ec852f9ec7
-- title:
--   Proposition 4.28 — ‖(1 − Π^unif_{j+1})(Π_ρVΠ_ρ)Π^unif_j‖ ≤ 8√δ for every primitive V
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   For every $j\in[0,T]$ and every primitive $V$ of the step decomposition (an algorithm unitary, $P$, $pC^{inv}_{lab}$, $pC^{for}_{lab}$ or $\widetilde{pC}_{edg}$, with the identity on the other registers): $\|(1-\Pi^{unif}_{j+1})(\Pi_\rho V\Pi_\rho)\Pi^{unif}_j\|\le8\sqrt\delta$.
--
--   Differences from the source:
--   - reading: C^out "forms a valid instance which can be created using c̃pWT" (p. 32) → the logical graph of C^out ∪ {ρ} is a forest (in ValidDesc); reason: the only property the proofs use (proof of Lemma 4.17, p. 33, via Lemma 4.7); "can be created" is not otherwise defined
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: color sequences τβ, maps ϕ : H → V_n ∪ {⊥}, locations of 𝒫 = (([0,M]∖{r})×{o}) ∪ (H×{i}) → lists with τβ = τ ++ [β]; ϕ as a map ↥H → Option (Fin |V_n|) used through a total function (⊥ off H); locations Sum.inl u / Sum.inr τ; P as its set of pairs; reason: a change of representation; same objects
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Proposition 4.28, p. 42

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Proposition 4.28** (Miloschewsky–Podder, arXiv:2609.20651v1, Proposition 4.28, p. 42). For any `j ∈ [0, T]`
and any primitive `V`, `‖(1 − Π^{unif}_{j+1})(Π_ρ V Π_ρ) Π^{unif}_j‖ ≤ 8√δ`.

**Formalization Note.** "Any primitive `V`": an algorithm unitary, `P`, `pC^{inv}_lab`, `pC^{for}_lab` or
`p̃C_edg` (`IsStepPrim`), with the identity on the other registers (any finite workspace); `‖·‖` is the
operator norm. Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem proposition_4_28 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (j : ℕ) (hj : j ≤ (numSteps q))
    (V : Hil ((QReg n × W) × Db (n / 2) G) →L[ℂ] Hil ((QReg n × W) × Db (n / 2) G))
    (hV : IsStepPrim (n / 2) G W V) :
    ‖(1 - projUnifA (n / 2) G ρ σ W (numSteps q) (j + 1)).comp ((projRho (n / 2) G W ρ).comp (V.comp
      ((projRho (n / 2) G W ρ).comp (projUnifA (n / 2) G ρ σ W (numSteps q) j))))‖ ≤
      8 * Real.sqrt (deltaT n (numSteps q)) := by sorry

end WeldedTreeHard
