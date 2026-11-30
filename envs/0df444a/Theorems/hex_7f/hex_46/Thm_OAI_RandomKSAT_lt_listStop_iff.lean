-- Prove2me | Theorems.hex_7f.hex_46.Thm_OAI_RandomKSAT_lt_listStop_iff
-- name    : OAI.RandomKSAT.lt_listStop_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T18:23:42.747319+00:00
-- url     : https://prove2.me/theorems/7f4652c9-2bbe-460d-b279-a150d26c88ef
-- title:
--   Characterization of the failure time of a finite list of clauses
-- statement:
--   Fix $n,k\in\mathbb N$. A *clause* of width $k$ on the variables $[n]=\{0,1,\dots,n-1\}$ is a pair $c=(V,\beta)$ of a $k$-element set $V\subseteq[n]$ (the *support* of $c$) and signs $\beta:V\to\{\mathrm T,\mathrm F\}$; an assignment $x:[n]\to\{\mathrm T,\mathrm F\}$ *satisfies* $c$ if $x(v)=\beta(v)$ for at least one $v\in V$. A finite list of clauses is *satisfiable* if one assignment satisfies all of its members. For a list $l=(c_1,\dots,c_L)$ of clauses and $m\in\mathbb N$ let $l_{\le m}=(c_1,\dots,c_{\min(m,L)})$ be its prefix of length $m$ (all of $l$ when $m\ge L$), and define the *failure time*
--   $$
--   \tau(l)=\min\big\{m\in\mathbb N:\ m=L+1\ \text{or}\ l_{\le m}\ \text{is not satisfiable}\big\}.
--   $$
--   Thus $\tau(l)\le L+1$, and $\tau(l)=L+1$ when $l$ itself is satisfiable.
--
--   **Theorem.** For every list $l$ of clauses, of length $L$, and every $m\in\mathbb N$,
--   $$
--   m<\tau(l)\iff m\le L\ \text{ and }\ l_{\le m}\ \text{is satisfiable}.
--   $$
--
--   Since prefixes of a satisfiable list are satisfiable, this says that $\tau(l)$ is the length of the shortest unsatisfiable prefix of $l$ (or $L+1$ if there is none), and it reduces any statement about $\tau$ to statements about satisfiability of prefixes. It is the basic tool for computing how the failure time changes when a clause is inserted into the list.
--
--   **Formalization Note** $\tau(l)$ is `listStop l`, defined by `Nat.find` for the predicate `m = l.length + 1 ∨ ¬ listSAT (l.take m)`; the prefix $l_{\le m}$ is `l.take m`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/SATVariance/BystanderStops.lean#L36-L50

import Mathlib
import Definitions.hex_a5.hex_51.Def_SATVariance
import Definitions.hex_cb.hex_a1.Def_OAI_Probability_SATVariance_ClauseCombinatorics__SATVariance
import Definitions.hex_06.hex_3d.Def_OAI_Probability_SATVariance_FrozenReplacement__SATVariance
import Definitions.hex_04.hex_00.Def_OAI_Probability_SATVariance_BlockKilling
import Definitions.hex_4d.hex_ba.Def_OAI_Probability_SATVariance_MarkovReplacement__SATVariance
import Definitions.hex_b3.hex_6d.Def_OAI_Probability_SATVariance_FiniteVariance
import Definitions.hex_75.hex_ca.Def_OAI_Probability_SATVariance_LifetimePotential
import Definitions.hex_85.hex_34.Def_OAI_Probability_SATVariance_RootDisintegration__SATVariance
import Definitions.hex_02.hex_f0.Def_OAI_Probability_SATVariance_FiberRefresh
import Definitions.hex_17.hex_72.Def_OAI_Probability_SATVariance_PairEvolution
import Definitions.hex_21.hex_dd.Def_OAI_Probability_SATVariance_HiddenTests
import Definitions.hex_f5.hex_4c.Def_OAI_Probability_SATVariance_WeightedRewards
import Definitions.hex_ae.hex_75.Def_OAI_Probability_SATVariance_CountMoments
import Definitions.hex_67.hex_e1.Def_OAI_Probability_SATVariance_SupportProbabilities__SATVariance
import Definitions.hex_c3.hex_7b.Def_OAI_Probability_SATVariance_OmissionCompression
import Definitions.hex_26.hex_a8.Def_OAI_Probability_SATVariance_CapBridge
import Definitions.hex_b9.hex_fc.Def_OAI_Probability_SATVariance_ShuffleAverages
import Definitions.hex_b9.hex_ab.Def_OAI_Probability_SATVariance_BystanderStops

open OAI OAI.RandomKSAT
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

theorem OAI.RandomKSAT.lt_listStop_iff {n k m : ℕ} (l : List (Clause n k)) :
    m < listStop l ↔ m ≤ l.length ∧ listSAT (l.take m) := by sorry
