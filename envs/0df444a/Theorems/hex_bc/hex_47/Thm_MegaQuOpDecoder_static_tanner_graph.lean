-- Prove2me | Theorems.hex_bc.hex_47.Thm_MegaQuOpDecoder_static_tanner_graph
-- name    : MegaQuOpDecoder.static_tanner_graph
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:08.220112+00:00
-- url     : https://prove2.me/theorems/bc47cbe7-2dcf-5120-8cd7-58319369ed10
-- title:
--   Static Tanner graph with updated priors — duplicate-column mechanisms change only the priors (iterated $p_{\mathrm{comb}}$)
-- statement:
--   Let $(H,p)$ be a detector error model on finite sets $D$ of detectors and $E$ of mechanisms, with priors $p_e\in[0,1]$. Let $F$ be any finite family of added (CM) mechanisms with detector columns $G\in\mathbb F_2^{D\times F}$ and priors $q_f\in[0,1]$, each of which triggers exactly the same detectors as some base mechanism: $G_{df}=H_{d\,\iota(f)}$ for a map $\iota:F\to E$. All mechanisms occur independently. Define the updated prior $p'_e$ by folding $p_{\mathrm{comb}}$ over $\{e\}\cup\iota^{-1}(e)$. Then:
--
--   1. the enlarged DEM $([H\mid G],(p,q))$ over $E\sqcup F$ has the same syndrome law as the unchanged Tanner graph $H$ with the priors $p'$: incorporating the CMs changes only the priors;
--   2. $0\le p'_e\le1$ for every $e$;
--   3. $p'_e=\tfrac12\big(1-(1-2p_e)\prod_{f:\,\iota(f)=e}(1-2q_f)\big)$;
--   4. with no added mechanisms ($F=\varnothing$) the updated priors are $p$: removing the CM mechanisms restores the memory priors.
--
--   Differences from the source:
--   - reading: "for every error mechanism introduced by a CM, there is an error mechanism in the accompanying SEC that triggers exactly the same set of detectors" (an observation about the WCA circuits of [35]) → hypothesis: a map $\iota:F\to E$ with $G_{df}=H_{d\,\iota(f)}$; reason: the circuits are not in the paper, so the observation is the premise; choosing a witness $\iota$ is equivalent to the existence statement, and the conclusion holds for every such choice.
--   - generalization: the DEM of a decoding window of a memory experiment with cat SECs → any finite DEM (any finite rows, any parity-check matrix, any finite family of added duplicate-column mechanisms, several per base column allowed, priors in $[0,1]$ including $0$ and $1$); reason: the window DEMs are instances, so the statement specializes to the page's claim for every window.
--   - generalization: "the same Tanner graph … with dynamically updated priors" → additionally the updated priors lie in $[0,1]$ and have the closed form $\tfrac12(1-(1-2p_e)\prod(1-2q_f))$; reason: extra conclusions; dropping them leaves the page's claim.
--   - encoding: "restore the ordinary-memory priors when it leaves" → the updated prior for the empty family of added mechanisms equals $p$; reason: a window without cat SECs has no added mechanisms, and its DEM is $(H,p)$.
--   - encoding: independent mechanisms, syndrome law → product of Bernoulli weights over $E\sqcup F$, syndrome law as a finite sum; reason: Lean convention, no instance changes; the enlarged law is defined independently of $p'$, so the identity is not true by definition.
-- source:
--   Ye, Maksymov, Delfosse, arXiv:2608.25027v2, Static Tanner graph with updated priors (Sec. II C, PDF 4), p. 4

import Mathlib
import Definitions.hex_3a.hex_6c.Def_MegaQuOpDecoder_DEM

set_option autoImplicit false

open Finset

namespace MegaQuOpDecoder

/-- Sec. II C, p. 4 — a fixed Tanner graph with updated priors.

Let `M = (H, p)` be a DEM with priors in `[0, 1]` and let `F` be any finite family of added
(CM) mechanisms with detector columns `G` and priors `q f ∈ [0, 1]`, each of which triggers
exactly the same detectors as some base mechanism `ι f` (`G d f = H d (ι f)`). All mechanisms
are independent. Then

1. the enlarged DEM `([H | G], (p, q))` has the same syndrome law as the unchanged Tanner graph
   `H` with the updated priors `p'(e)`, obtained by folding `p_comb` over `{e} ∪ ι⁻¹(e)`;
2. the updated priors are probabilities;
3. `p'(e) = (1 - (1 - 2 p e) ∏_{ι f = e} (1 - 2 q f)) / 2`;
4. with no added mechanisms the updated priors are the original priors `p` (removing the CM
   mechanisms restores the memory priors). -/
theorem static_tanner_graph {D E F : Type*} [Fintype D] [DecidableEq D] [Fintype E]
    [DecidableEq E] [Fintype F] [DecidableEq F] (M : DEM D E) (hM : M.IsValid)
    (G : Matrix D F (ZMod 2)) (q : F → ℝ) (hq : ∀ f, 0 ≤ q f ∧ q f ≤ 1)
    (ι : F → E) (hι : ∀ d f, G d f = M.check d (ι f)) :
    (∀ s : D → ZMod 2,
        (M.addMechanisms G q).syndromeLaw s =
          (M.withPriors (updatedPrior M.prior q ι)).syndromeLaw s) ∧
    (∀ e, 0 ≤ updatedPrior M.prior q ι e ∧ updatedPrior M.prior q ι e ≤ 1) ∧
    (∀ e, updatedPrior M.prior q ι e =
        (1 - (1 - 2 * M.prior e) * ∏ f ∈ univ.filter (fun f => ι f = e), (1 - 2 * q f)) / 2) ∧
    (∀ (ι₀ : Empty → E) (q₀ : Empty → ℝ), updatedPrior M.prior q₀ ι₀ = M.prior) := by sorry

end MegaQuOpDecoder
