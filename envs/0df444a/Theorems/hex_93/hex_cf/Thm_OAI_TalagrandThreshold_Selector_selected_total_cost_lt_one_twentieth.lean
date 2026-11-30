-- Prove2me | Theorems.hex_93.hex_cf.Thm_OAI_TalagrandThreshold_Selector_selected_total_cost_lt_one_twentieth
-- name    : OAI.TalagrandThreshold.Selector.selected_total_cost_lt_one_twentieth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T13:19:59.868899+00:00
-- url     : https://prove2.me/theorems/93cf3171-b358-421c-9eb9-6c4cc2ecc14e
-- title:
--   The total selected cost is below one twentieth
-- statement:
--   Fix $s\in\mathbb{N}$. Colors are $0,\dots,s$ and a coloring of a finite set $X$ is a map $a:X\to\{0,\dots,s\}$. For colorings $a,z$ with $z\le a$ pointwise, the changed set is $\{x:z(x)<a(x)\}$, and the profile $n_{a,z}(i,h)$ counts points with final color $i<s$ and original color $h>i$. Write $r_i(n)=\sum_hn(i,h)$ for the row counts. For $p>0$ with $p\Sigma_s\le\frac12$, where $\Sigma_s=\sum_{i<s}256^{\,i+1}$, colors have probabilities $\pi_c=256^{c+1}p$ for $c<s$ and $\pi_s=1-p\Sigma_s$, and a coloring $a$ has mass $\prod_{x}\pi_{a(x)}$. A mass family assigns to each member $H$ of a family $\mathcal{F}$ of subsets of $X$ a probability vector $\mu_H$ on $X$ supported in $H$. A coloring $a$ is bad if no member $H$ has $\mu_H(\{x:a(x)\le i\})\ge1-2^{-(i+1)}$ for all $i<s$. A coloring $z$ is a selected move of $a$ if, for some member $H_0$, it is a feasible earlier coloring of $a$ with changed set inside $H_0$ and of minimum movement $\sum_x(a(x)-z(x))$ among those. For a final coloring $z$, the selected originals are the bad $a$ having $z$ as a selected move, and the selected profiles are their profiles $n_{a,z}$. Then
--   $$
--   \sum_{a\text{ bad}}\ \sum_{z\text{ selected move of }a}\mathrm{mass}(a)\,p^{|\{x:z(x)<a(x)\}|}<\frac1{20} .
--   $$
--
--   The expected cost of the selector's cover, restricted to bad colorings, is small. This is the counting half of the selector argument.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/ExpectationThreshold/SelectorGlobalCost.lean#L131-L148

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Definitions.hex_f4.hex_89.Def_TalagrandExpectationThreshold
import Definitions.hex_17.hex_76.Def_OAI_Combinatorics_ExpectationThreshold_Model
import Definitions.hex_a0.hex_44.Def_OAI_Combinatorics_ExpectationThreshold_Basic
import Definitions.hex_8e.hex_76.Def_OAI_Combinatorics_ExpectationThreshold_RoundingMasses
import Definitions.hex_4d.hex_0a.Def_OAI_Combinatorics_ExpectationThreshold_ProbabilityFinite
import Definitions.hex_5c.hex_42.Def_OAI_Combinatorics_ExpectationThreshold_ProbabilityProduct
import Definitions.hex_d2.hex_64.Def_OAI_Combinatorics_ExpectationThreshold_RoundingExpectation
import Definitions.hex_39.hex_4b.Def_OAI_Combinatorics_ExpectationThreshold_ProbabilityColors
import Definitions.hex_cc.hex_e6.Def_OAI_Combinatorics_ExpectationThreshold_ScaleBounds
import Definitions.hex_b9.hex_7e.Def_OAI_Combinatorics_ExpectationThreshold_SelectorTruncationDefinitions
import Definitions.hex_f3.hex_a6.Def_OAI_Combinatorics_ExpectationThreshold_SelectorDefinitions
import Definitions.hex_19.hex_0c.Def_OAI_Combinatorics_ExpectationThreshold_SelectorFeasibility
import Definitions.hex_62.hex_7d.Def_OAI_Combinatorics_ExpectationThreshold_SelectorCountingEncoding
import Definitions.hex_e1.hex_9d.Def_OAI_Combinatorics_ExpectationThreshold_SelectorCountingWords
import Definitions.hex_62.hex_75.Def_OAI_Combinatorics_ExpectationThreshold_SelectorCountingWordsTransport
import Definitions.hex_dc.hex_03.Def_OAI_Combinatorics_ExpectationThreshold_SelectorCountingEncodingRows
import Definitions.hex_82.hex_f1.Def_OAI_Combinatorics_ExpectationThreshold_SelectorProfile
import Definitions.hex_7f.hex_2c.Def_OAI_Combinatorics_ExpectationThreshold_SelectorCountingEncodingBound
import Definitions.hex_39.hex_4c.Def_OAI_Combinatorics_ExpectationThreshold_SelectorDelay
import Definitions.hex_12.hex_27.Def_OAI_Combinatorics_ExpectationThreshold_SelectorCommonWitness
import Definitions.hex_26.hex_b6.Def_OAI_Combinatorics_ExpectationThreshold_TupleCoefficients
import Definitions.hex_0b.hex_6a.Def_OAI_Combinatorics_ExpectationThreshold_SelectorGlobalCost

open OAI OAI.TalagrandThreshold OAI.TalagrandThreshold.Selector
open scoped BigOperators Classical
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {F : Family α} {s : ℕ}

theorem OAI.TalagrandThreshold.Selector.selected_total_cost_lt_one_twentieth (mu : MassFamily F)
    (p : ℝ) (s : ℕ) (hp : 0 < p) (hs : p * scaleSum s ≤ 1 / 2) :
    (∑ a ∈ (Finset.univ : Finset (Coloring α s)).filter (Bad mu),
      ∑ z ∈ selectedMoves mu a, colorMass p s a * p ^ (changes a z).card) < 1 / 20 := by sorry
