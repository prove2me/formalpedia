-- Prove2me | Theorems.hex_5a.hex_28.Thm_WeldedTreeHard_proposition_4_18
-- name    : WeldedTreeHard.proposition_4_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:13.215754+00:00
-- url     : https://prove2.me/theorems/5a281959-924a-5f6b-b48c-d33fcaed7dcf
-- title:
--   Proposition 4.18 — (1 − Π^unif_j)(Π_ρ V Π_ρ)Π^unif_j = 0 for algorithm unitaries and the XOR operator
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   For every $j\in[0,T+1]$ and every $V$ that is an algorithm unitary (on $X\otimes Y\otimes W$, any finite workspace) or the XOR operator $P$, each with the identity on the other registers: $(1-\Pi^{unif}_j)(\Pi_\rho V\Pi_\rho)\Pi^{unif}_j=0$.
--
--   Differences from the source:
--   - reading: C^out "forms a valid instance which can be created using c̃pWT" (p. 32) → the logical graph of C^out ∪ {ρ} is a forest (in ValidDesc); reason: the only property the proofs use (proof of Lemma 4.17, p. 33, via Lemma 4.7); "can be created" is not otherwise defined
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: color sequences τβ, maps ϕ : H → V_n ∪ {⊥}, locations of 𝒫 = (([0,M]∖{r})×{o}) ∪ (H×{i}) → lists with τβ = τ ++ [β]; ϕ as a map ↥H → Option (Fin |V_n|) used through a total function (⊥ off H); locations Sum.inl u / Sum.inr τ; P as its set of pairs; reason: a change of representation; same objects
--   - encoding: σ ∈ {→, ←} → σ : Bool (true = →); reason: a relabeling
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Proposition 4.18, p. 34

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Proposition 4.18** (Miloschewsky–Podder, arXiv:2609.20651v1, Proposition 4.18, p. 34). Letting `V` be either
an algorithm unitary `A_i` or an XOR operator `P`, `(1 − Π^{unif}_j)(Π_ρ V Π_ρ) Π^{unif}_j = 0`.

**Formalization Note.** For every `j ∈ [0, T + 1]`, every unitary on `X ⊗ Y ⊗ W` (any finite workspace `W`)
and the published XOR operator `P`, each with the identity on the other registers. Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem proposition_4_18 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (j : ℕ) (hj : j ≤ (numSteps q) + 1)
    (V : Hil ((QReg n × W) × Db (n / 2) G) →L[ℂ] Hil ((QReg n × W) × Db (n / 2) G))
    (hV : (∃ U ∈ Matrix.unitaryGroup (QReg n × W) ℂ, V = liftAlgU U) ∨
      V = liftOracle (xorP (n / 2) G)) :
    (1 - projUnifA (n / 2) G ρ σ W (numSteps q) j).comp ((projRho (n / 2) G W ρ).comp (V.comp
      ((projRho (n / 2) G W ρ).comp (projUnifA (n / 2) G ρ σ W (numSteps q) j)))) = 0 := by sorry

end WeldedTreeHard
