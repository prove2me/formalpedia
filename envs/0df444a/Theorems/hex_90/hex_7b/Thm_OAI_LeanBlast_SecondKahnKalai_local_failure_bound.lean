-- Prove2me | Theorems.hex_90.hex_7b.Thm_OAI_LeanBlast_SecondKahnKalai_local_failure_bound
-- name    : OAI.LeanBlast.SecondKahnKalai.local_failure_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T02:10:12.462161+00:00
-- url     : https://prove2.me/theorems/907b847b-de7b-4cab-957b-64a533ab842c
-- title:
--   Exponential bound on local failure of the resampling transition
-- statement:
--   Let $X$ be a finite set, $B$ a finite index set, $\nu$ a probability vector on $B$ with $\nu(b)>0$ for every $b$, and $(A_b)_{b\in B}$ subsets of $X$. Let $0<\rho<1$, $a\ge 0$ and let $m\ge 1$ be an integer. Assume:
--
--   1. $|A_b|\le m$ for every $b\in B$;
--   2. $\nu$ is $a$-spread for $A$: $\nu(\{b\in B: J\subseteq A_b\})\le a^{|J|}$ for every nonempty $J\subseteq X$;
--   3. $a/\rho\le e^{-50}$.
--
--   For $Y,W\subseteq X$ and $c,b\in B$ let
--   $$
--   Z_\rho(Y)=\sum_{e\in B:\ A_e\subseteq Y}\nu(e)\,\rho^{-|A_e|},\qquad K_W(c,b)=\nu(c)\,\frac{\mathbf{1}\{A_b\subseteq W\cup A_c\}\,\nu(b)\,\rho^{-|A_b|}}{Z_\rho(W\cup A_c)},
--   $$
--   so that $K_W$ is the probability distribution on $B\times B$ of one resampling step at $W$ (source $c$ drawn from $\nu$, target $b$ drawn with probability proportional to $\nu(b)\rho^{-|A_b|}$ among the labels contained in $W\cup A_c$); write $K_W(E)=\sum_{(c,b)\in E}K_W(c,b)$. The pair $(c,b)$ is a *local success* at $W$ if
--   $$
--   e^{-10m}\le Z_\rho(W\cup A_c)\quad\text{and}\quad |A_b\setminus W|\le\lfloor m/2\rfloor,
--   $$
--   and a *local failure* otherwise. With $\mathbb{E}_\rho[g]=\sum_{W\subseteq X}\rho^{|W|}(1-\rho)^{|X\setminus W|}g(W)$ the expectation over a $\rho$-random subset $W\subseteq X$,
--   $$
--   \mathbb{E}_\rho\Big[K_W\big(\{(c,b):\ (c,b)\ \text{is a local failure at}\ W\}\big)\Big]\;\le\;e^{-9m}.
--   $$
--
--   A resampling step fails locally when the observed set has exponentially small density or when the retained fragment $A_b\setminus W$ of the target label exceeds half the capacity $m$; the theorem says that, averaged over the random set, this happens with probability at most $e^{-9m}$. This is the bound on the failure term in the expectation recursion for the bad-node potential of a probability tree.
--
--   **Formalization Note** Local failure is `LocalFailure ν A ρ m W c b`, the negation of `LocalSuccess`, whose fragment condition `(A b \ W).card ≤ m / 2` uses natural-number floor division. Spread is `IsSpread ν A a`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/GraphThreshold/LocalFailure.lean#L246-L281

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Monotone
import Definitions.hex_55.hex_1c.Def_SecondKahnKalai
import Definitions.hex_d1.hex_c5.Def_OAI_Combinatorics_GraphThreshold_GraphEncoding
import Definitions.hex_59.hex_5c.Def_OAI_Combinatorics_GraphThreshold_GraphProbability
import Definitions.hex_0f.hex_f8.Def_OAI_Combinatorics_GraphThreshold_EmbeddingExtension
import Definitions.hex_10.hex_1e.Def_OAI_Combinatorics_GraphThreshold_GraphSupport
import Definitions.hex_ef.hex_07.Def_OAI_Combinatorics_GraphThreshold_Basic
import Definitions.hex_1b.hex_9f.Def_OAI_Combinatorics_GraphThreshold_FiniteProbability
import Definitions.hex_5c.hex_da.Def_OAI_Combinatorics_GraphThreshold_CopyOrbits
import Definitions.hex_06.hex_66.Def_OAI_Combinatorics_GraphThreshold_GraphExpectedCopies
import Definitions.hex_aa.hex_d2.Def_OAI_Combinatorics_GraphThreshold_GraphCopies
import Definitions.hex_ec.hex_6a.Def_OAI_Combinatorics_GraphThreshold_ProbabilityTree
import Definitions.hex_c8.hex_17.Def_OAI_Combinatorics_GraphThreshold_LocalFailureNumerics
import Definitions.hex_88.hex_c1.Def_OAI_Combinatorics_GraphThreshold_Predecessor
import Definitions.hex_d8.hex_c8.Def_OAI_Combinatorics_GraphThreshold_GraphHierarchy
import Definitions.hex_74.hex_6b.Def_OAI_Combinatorics_GraphThreshold_BernoulliCoupling
import Definitions.hex_6c.hex_5a.Def_OAI_Combinatorics_GraphThreshold_AdaptiveTrials
import Definitions.hex_f1.hex_82.Def_OAI_Combinatorics_GraphThreshold_ProbabilityTreeFacts
import Definitions.hex_74.hex_69.Def_OAI_Combinatorics_GraphThreshold_ProbabilityTreeTrim
import Definitions.hex_34.hex_33.Def_OAI_Combinatorics_GraphThreshold_CapacityIteration
import Definitions.hex_74.hex_29.Def_OAI_Combinatorics_GraphThreshold_Resampling
import Definitions.hex_af.hex_01.Def_OAI_Combinatorics_GraphThreshold_ResamplingEvents
import Definitions.hex_de.hex_b0.Def_OAI_Combinatorics_GraphThreshold_TreeReductionData
import Definitions.hex_b2.hex_12.Def_OAI_Combinatorics_GraphThreshold_TreeReduction
import Definitions.hex_ab.hex_8f.Def_OAI_Combinatorics_GraphThreshold_OutsideChangeOfMeasure

open OAI OAI.LeanBlast OAI.LeanBlast.SecondKahnKalai
open Finset
variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B]

theorem OAI.LeanBlast.SecondKahnKalai.local_failure_bound (ν : FiniteLaw B) (A : B → Finset X)
    {ρ a : ℝ} (hν : ν.IsPositive) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (m : ℕ) (hm : 1 ≤ m) (hsize : ∀ b, (A b).card ≤ m)
    (hspread : IsSpread ν A a) (ha : 0 ≤ a) (hratio : a / ρ ≤ Real.exp (-50)) :
    bernoulliExpectation ρ (fun W => (resamplingLaw ν A ρ W hν hρ).prob
      (fun cb => LocalFailure ν A ρ m W cb.1 cb.2)) ≤ Real.exp (-9 * (m : ℝ)) := by sorry
