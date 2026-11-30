-- Prove2me | Theorems.hex_4e.hex_cb.Thm_SPGT_Tools_lemma_3_2
-- name    : SPGT.Tools.lemma_3_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:29.55013+00:00
-- url     : https://prove2.me/theorems/4ecb42b2-d34d-55bb-b0c3-4dbd050fd75f
-- title:
--   CRST 3.2: a path meeting an antipath
-- statement:
--   Let $p_1\cdots p_m$ be a path in a Berge graph $G$, let $2\le s\le m-2$, and let $p_s$-$q_1$-$\cdots$-$q_n$-$p_{s+1}$ be an antipath with $n\ge 2$ odd. Assume each $q_i$ has a neighbour in $\{p_1,\dots,p_{s-1}\}$ and a neighbour in $\{p_{s+2},\dots,p_m\}$. Then either $s\ge 3$ and the only nonedges between $\{p_{s-2},\dots,p_{s+2}\}$ and $\{q_1,\dots,q_n\}$ are $p_{s-1}q_n,p_sq_1,p_{s+1}q_n$; or $s\le m-3$ and the only nonedges between $\{p_{s-1},\dots,p_{s+3}\}$ and $\{q_1,\dots,q_n\}$ are $p_sq_1,p_{s+1}q_n,p_{s+2}q_1$.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 66, 3.2 (0-based index $k=s-1$ in Lean)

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

theorem lemma_3_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (P Q : List V) (hP : IsInducedPath G P)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 3 ≤ P.length) (ps ps1 : V) (hps : P[k]? = some ps)
    (hps1 : P[k + 1]? = some ps1) (hQ : IsInducedPath Gᶜ (ps :: (Q ++ [ps1])))
    (hn : Odd Q.length) (hn2 : 2 ≤ Q.length)
    (hnb1 : ∀ q ∈ Q, ∃ t p, t < k ∧ P[t]? = some p ∧ G.Adj q p)
    (hnb2 : ∀ q ∈ Q, ∃ t p, k + 2 ≤ t ∧ P[t]? = some p ∧ G.Adj q p) :
    (2 ≤ k ∧ ∀ t p j q, k ≤ t + 2 → t ≤ k + 2 → P[t]? = some p → Q[j]? = some q →
        (¬ G.Adj p q ↔ (t + 1 = k ∧ j + 1 = Q.length) ∨ (t = k ∧ j = 0) ∨
          (t = k + 1 ∧ j + 1 = Q.length))) ∨
      (k + 4 ≤ P.length ∧ ∀ t p j q, k ≤ t + 1 → t ≤ k + 3 → P[t]? = some p → Q[j]? = some q →
        (¬ G.Adj p q ↔ (t = k ∧ j = 0) ∨ (t = k + 1 ∧ j + 1 = Q.length) ∨
          (t = k + 2 ∧ j = 0))) := by sorry

end SPGT.Tools
