-- Prove2me | Theorems.hex_97.hex_c9.Thm_SPGT_S58_lemma_6_1_c11
-- name    : SPGT.S58.lemma_6_1_c11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:31:25.997506+00:00
-- url     : https://prove2.me/theorems/97c97e53-f8fa-4cd5-a48e-85eae33bafe7
-- title:
--   CRST 6.1, claim (11): choice of b and the edges f_1, f_2
-- statement:
--   Setting (proof of CRST 6.1, even case: the antipath $Q$ has an even number of edges): $G$ is Berge and contains $L(H)$, where $H$ is a bipartite subdivision of a cyclically 3-connected graph $J$ (an appearance $R$ of $J$ in $G$); $Q$ is an antipath of $G$ with vertex set $Y$, $|Y|\ge 2$, every $y\in Y$ is major; $X$ is the set of $Y$-complete edges of $H$, $X_1$ (resp. $X_2$) the set of edges complete to $Y$ minus its first (resp. last) vertex but not $Y$-complete; $X$ does not saturate $H$ while $X\cup X_1$ and $X\cup X_2$ do, and claims (8) and (9) of the proof hold. (This is the hypothesis $\mathrm{CoreSetting}$ of definition SPGT_S61f.)
--
--   Then either one of the outcomes of the theorem holds ($\mathrm{CoreOut}$ of SPGT_S61f: $J$ is $K_4$ or $K_{3,3}$ with an odd branch of length $\ge 3$; or $H$ is degenerate and $J$ appears overshadowed in $\overline G$ in the explicit $K_4$ / $K_{3,3}$ configurations; or $L(H)$ has eight vertices with $J=K_4$; or $J=K_4$ with the four $X$-edges forming the configuration of claim (1)), or there is a branch-vertex $b$ of $H$ with three distinct neighbours $b_1,b_2,b_3$ in $J$ such that, writing $B_i$ for the branch between $b$ and $b_i$ and $e_i$ for its edge at $b$, we have $e_1\in X_1$, $e_2\in X_2$, $e_3\in X$, and for $i=1,2$ there is an edge $f_i\in X$ incident with $b_i$ that does not meet $e_3$.
--
--   This is the choice of $b$ (with at least two edges of $H$ at $b$ not in $X$ and $B_3$ as long as possible) followed by claim (11).
-- source:
--   Chudnovsky–Robertson–Seymour–Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), proof of Theorem 6.1 (even case), choice of b on p. 87 and claim (11), p. 90

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_2f.hex_1d.Def_SPGT_S61f
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

open StrongPerfectGraph.Main SPGT

namespace SPGT.S58

theorem lemma_6_1_c11 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (Y : Set V) (Q : List V)
    (hS : SPGT.S61f.CoreSetting G J R Y Q) :
    SPGT.S61f.CoreOut G J R Y Q ∨
      ∃ b v₁ v₂ v₃ : W, SPGT.S61f.BConfig G J R Q b v₁ v₂ v₃ ∧
        (∃ f₁, SPGT.S61f.FGood G J R Q b v₃ v₁ f₁) ∧ ∃ f₂, SPGT.S61f.FGood G J R Q b v₃ v₂ f₂ := by sorry

end SPGT.S58
