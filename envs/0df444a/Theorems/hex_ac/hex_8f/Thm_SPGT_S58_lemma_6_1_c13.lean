-- Prove2me | Theorems.hex_ac.hex_8f.Thm_SPGT_S58_lemma_6_1_c13
-- name    : SPGT.S58.lemma_6_1_c13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:31:15.78699+00:00
-- url     : https://prove2.me/theorems/ac8f4f9d-f6c5-5dd6-9c0a-a84d40b99972
-- title:
--   CRST 6.1, claim (13) and the final case b_1b_2 ∈ X
-- statement:
--   Setting (proof of CRST 6.1, even case: the antipath $Q$ has an even number of edges): $G$ is Berge and contains $L(H)$, where $H$ is a bipartite subdivision of a cyclically 3-connected graph $J$ (an appearance $R$ of $J$ in $G$); $Q$ is an antipath of $G$ with vertex set $Y$, $|Y|\ge 2$, every $y\in Y$ is major; $X$ is the set of $Y$-complete edges of $H$, $X_1$ (resp. $X_2$) the set of edges complete to $Y$ minus its first (resp. last) vertex but not $Y$-complete; $X$ does not saturate $H$ while $X\cup X_1$ and $X\cup X_2$ do, and claims (8) and (9) of the proof hold. (This is the hypothesis $\mathrm{CoreSetting}$ of definition SPGT_S61f.)
--
--   Let $b$ be a branch-vertex with distinct $J$-neighbours $b_1,b_2$ such that the edge $e_1$ of the branch $B_1$ at $b$ is in $X_1$ and the edge $e_2$ of $B_2$ at $b$ is in $X_2$. If $b_1b_2$ is an edge of $H$ (a branch of length one) and $b_1b_2\in X$, then one of the outcomes of the theorem holds ($\mathrm{CoreOut}$ of SPGT_S61f: $J$ is $K_4$ or $K_{3,3}$ with an odd branch of length $\ge 3$; or $H$ is degenerate and $J$ appears overshadowed in $\overline G$ in the explicit $K_4$ / $K_{3,3}$ configurations; or $L(H)$ has eight vertices with $J=K_4$; or $J=K_4$ with the four $X$-edges forming the configuration of claim (1)).
--
--   This is the last case of the proof of CRST 6.1: the paragraph before claim (13), claim (13), and the final paragraph of the proof.
-- source:
--   Chudnovsky–Robertson–Seymour–Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), proof of Theorem 6.1 (even case), p. 91 (paragraph before (13)), claim (13), and final paragraph, pp. 91–92

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_2f.hex_1d.Def_SPGT_S61f
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

open StrongPerfectGraph.Main SPGT

namespace SPGT.S58

theorem lemma_6_1_c13 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (Y : Set V) (Q : List V)
    (hS : SPGT.S61f.CoreSetting G J R Y Q)
    (b v₁ v₂ : W) (hb₁ : J.Adj b v₁) (hb₂ : J.Adj b v₂) (hv : v₁ ≠ v₂)
    (he₁ : ∃ e, (R b v₁).head? = some e ∧ e ∈ SPGT.S61.Xone G Q)
    (he₂ : ∃ e, (R b v₂).head? = some e ∧ e ∈ SPGT.S61.Xtwo G Q)
    (h₁₂ : J.Adj v₁ v₂) (g : V) (hg : R v₁ v₂ = [g]) (hgX : g ∈ SPGT.S61.Ycomp G Q) :
    SPGT.S61f.CoreOut G J R Y Q := by sorry

end SPGT.S58
