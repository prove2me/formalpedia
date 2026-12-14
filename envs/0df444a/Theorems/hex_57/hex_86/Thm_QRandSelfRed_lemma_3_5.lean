-- Prove2me | Theorems.hex_57.hex_86.Thm_QRandSelfRed_lemma_3_5
-- name    : QRandSelfRed.lemma_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:15.54113+00:00
-- url     : https://prove2.me/theorems/5786c52b-c412-51f0-8da9-e19be927bcde
-- title:
--   Lemma 3.5 — for certified G and fixed v ∈ W_G, Pr_Ω[Mv ∈ ℒ_{G,Ω}(v)] ≥ 1 − (1 − ε^{2t+1})^R
-- statement:
--   Let $0<\varepsilon\le1$, $t\ge1$, and let $V$ be a subspace with the sampling property of Lemma 3.1 for $A=\{z:\mathcal O(z)=Mz\}$. Assume $G$ is certified ($h_i=Mg_i$ for all pairs). For every fixed $v\in W_G=V+\mathrm{span}\{g_i\}$, if $\Omega$ is a uniformly random table for $G$ with $R$ trials, then $\Pr_\Omega[Mv\in\mathcal L_{G,\Omega}(v)]\ge1-(1-\varepsilon^{2t+1})^R$.
--
--   Differences from the source:
--   - generalization: the hidden BR subspace V of Lemma 3.1 → every subspace V with Lemma 3.1's sampling property (BRSampling), every t ≥ 1, every 0 < ε ≤ 1; reason: the proof uses only the sampling property of V; Lemma 3.1's V has it
--   - encoding: independent uniform vectors a_{α,r,i}, b_{α,r,i} → a uniform function on the table index set (unifProb over Table); reason: the same distribution
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Lemma 3.5, p. 15

import Definitions.hex_d9.hex_ea.Def_QRandSelfRed_BR

namespace QRandSelfRed

open Matrix

/-- **Lemma 3.5** (arXiv:2609.39823v1, Lemma 3.5, p. 15). "Assume `G` is certified. For every
fixed `v ∈ W_G`, `Pr_Ω[Mv ∈ ℒ_{G,Ω}(v)] ≥ 1 − (1 − ε^{2t+1})^R`."

`V` is any subspace with the sampling property of Lemma 3.1 (`BRSampling`), `W_G = V + span{g}`;
`G` and `v` are fixed before the table, which is uniform over all tables for `G` with `R`
trials. -/
theorem lemma_3_5 {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n t R : ℕ} (ht : 1 ≤ t)
    (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (V : Submodule 𝔽 (Fin n → 𝔽)) (hV : BRSampling M O ε t V)
    (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (hG : Certified M G) (v : Fin n → 𝔽)
    (hv : v ∈ WG V G) :
    unifProb (fun Ω : Table 𝔽 n G.length t R => M *ᵥ v ∈ candList O G Ω v) ≥
      1 - (1 - ε ^ (2 * t + 1)) ^ R := by sorry
