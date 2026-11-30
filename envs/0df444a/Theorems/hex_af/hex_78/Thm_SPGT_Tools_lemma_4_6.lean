-- Prove2me | Theorems.hex_af.hex_78.Thm_SPGT_Tools_lemma_4_6
-- name    : SPGT.Tools.lemma_4_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:34.953959+00:00
-- url     : https://prove2.me/theorems/af789e8d-584f-5320-ae22-9d26095489ac
-- title:
--   CRST 4.6: kernels
-- statement:
--   Let $(A,B)$ be a skew partition of a Berge graph $G$, let $W\subseteq B$ be anticonnected and a kernel (some component of $A$ contains no $W$-complete vertex), and let $A_1$ be a component of $A$. Suppose every two nonadjacent vertices of $W$ with neighbours in $A_1$ are joined by an even path with interior in $A$, and every two adjacent vertices of $A_1$ with nonneighbours in $W$ are joined by an even antipath with interior in $B$. Then $G$ admits a balanced skew partition.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 71, 4.6

import Mathlib
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair

open StrongPerfectGraph.Main

namespace SPGT.Tools

theorem lemma_4_6 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (A B : Set V) (hAB : IsSkewPartition G A B)
    (W : Set V) (hWB : W ⊆ B) (hW : IsConnectedSet Gᶜ W)
    (hker : ∃ C, IsComponentOf G A C ∧ ∀ c ∈ C, ¬ IsCompleteTo G c W)
    (A1 : Set V) (hA1 : IsComponentOf G A A1)
    (hp : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v → u ≠ v → (∃ a ∈ A1, G.Adj u a) → (∃ a ∈ A1, G.Adj v a) →
      ∃ P, IsPathVia G P u v A ∧ Even (P.length - 1))
    (hq : ∀ u ∈ A1, ∀ v ∈ A1, G.Adj u v → (∃ w ∈ W, ¬ G.Adj u w) → (∃ w ∈ W, ¬ G.Adj v w) →
      ∃ Q, IsPathVia Gᶜ Q u v B ∧ Even (Q.length - 1)) :
    AdmitsBalancedSkewPartition G := by sorry

end SPGT.Tools
