-- Prove2me | Theorems.hex_99.hex_11.Thm_OAI_MatchingEntropy_entropy_barrier_ge_id
-- name    : OAI.MatchingEntropy.entropy_barrier_ge_id
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T01:28:49.403973+00:00
-- url     : https://prove2.me/theorems/9911907c-601b-42fc-afd6-d2ad290b7c9a
-- title:
--   The barrier $8(1-e^{-t})$ dominates $t$ on $[0,\log 8]$
-- statement:
--   For every real number $t$ with $0\le t\le\log 8$,
--
--   $$
--   t\;\le\;8\left(1-e^{-t}\right).
--   $$
--
--   Here $\log$ is the natural logarithm. In other words, the concave function $\phi(t)=8(1-e^{-t})$ lies above the identity on the whole interval $[0,\log 8]$.
--
--   The function $\phi$ is the barrier in the entropy defect bound for perfect matchings: for a loopless multigraph on $2m$ vertices and a point $y$ of its perfect matching polytope with marginal entropy $F=H(y)$, the bound reads $F-\mathcal H(y)\le 8m\left(1-e^{-F/m}\right)=m\,\phi(F/m)$, where $\mathcal H(y)\ge0$ is the largest entropy of a probability law on perfect matchings with mean $y$. Taking $t=F/m$, the lemma gives $F\le m\,\phi(F/m)$ whenever $F\le m\log 8$, so in this small-entropy regime the bound holds already because $\mathcal H(y)\ge0$; only the regime $F>m\log 8$ requires the rest of the argument.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/PerfectMatching/Main.lean#L24-L46

import Mathlib
import Definitions.hex_38.hex_0c.Def_MatchingEntropy
import Definitions.hex_01.hex_14.Def_OAI_Combinatorics_PerfectMatching_Model
import Definitions.hex_17.hex_df.Def_OAI_Combinatorics_PerfectMatching_Basic
import Definitions.hex_3e.hex_67.Def_OAI_Combinatorics_PerfectMatching_Duality
import Definitions.hex_cd.hex_32.Def_OAI_Combinatorics_PerfectMatching_Calculus
import Definitions.hex_41.hex_6c.Def_OAI_Combinatorics_PerfectMatching_SecondVariation
import Definitions.hex_52.hex_09.Def_OAI_Combinatorics_PerfectMatching_OddCuts
import Definitions.hex_26.hex_f2.Def_OAI_Combinatorics_PerfectMatching_Coupling
import Definitions.hex_9a.hex_a6.Def_OAI_Combinatorics_PerfectMatching_Contraction
import Definitions.hex_e3.hex_e2.Def_OAI_Combinatorics_PerfectMatching_Polytope
import Definitions.hex_3b.hex_2b.Def_OAI_Combinatorics_PerfectMatching_Face
import Definitions.hex_f3.hex_7a.Def_OAI_Combinatorics_PerfectMatching_Covariance
import Definitions.hex_17.hex_43.Def_OAI_Combinatorics_PerfectMatching_MatchingCovariance

open OAI OAI.MatchingEntropy
open scoped BigOperators Topology
open Filter
open Matrix
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem OAI.MatchingEntropy.entropy_barrier_ge_id {t : ℝ} (ht : 0 ≤ t) (h8 : t ≤ Real.log 8) :
    t ≤ 8 * (1-Real.exp (-t)) := by sorry
