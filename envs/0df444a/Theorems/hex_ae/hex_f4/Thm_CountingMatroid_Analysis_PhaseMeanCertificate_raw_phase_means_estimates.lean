-- Prove2me | Theorems.hex_ae.hex_f4.Thm_CountingMatroid_Analysis_PhaseMeanCertificate_raw_phase_means_estimates
-- name    : CountingMatroid.Analysis.PhaseMeanCertificate.raw_phase_means_estimates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-24T14:14:56.762906+00:00
-- url     : https://prove2.me/theorems/aef4d1f0-d869-4a88-818d-5a8a7ac245c3
-- title:
--   Concrete empirical means imply the raw phase-estimate certificate
-- statement:
--   Let $n,r\in\mathbb N$, and let $o_1,o_2$ be arbitrary Boolean independence-query functions on subsets of $[n]=\{0,\ldots,n-1\}$. Assume $n>0$. Let $p$ contain rational tolerances $0<\varepsilon<1$ and $0<\delta<1$, let $s=\operatorname{setup}(n,p)$ be the concrete schedule, and write $\rho=s.\rho$, $\eta=s.\eta$, and $N=s.\mathrm{observations}$. Fix any tape $t:\mathbb N\to\{0,1\}$ and phase $j\in\mathbb N$.
--
--   For paired states $S\subseteq[n]\times\{0,1\}$, let $d(S)=n-\operatorname{pairedRank}(r,o_1,o_2,S)$ with truncated subtraction. A transversal has one label per pair; a defect $(i,k)$ has the empty pair $i$ and full pair $k$, with $i\ne k$. Write $C_a$ for the sum of $(\rho^a)^{d(S)}$ over transversals and $D_{a,ik}$ for that sum over defect $(i,k)$. Put $I_{a,ik}=C_a/D_{a,ik}$. A cursor $c$ has good stored multipliers at phase $j$ when every table entry at $a\le j$ lies between $I_{a,ik}/4$ and $4I_{a,ik}$, and its current weight $w_{ik}$ lies between $I_{j,ik}/4$ and $4I_{j,ik}$.
--
--   At phase $j$, give a transversal weight $(\rho^j)^{d(S)}$, a defect weight $w_{ik}(\rho^j)^{d(S)}$, and an invalid state weight zero. Divide finite weighted sums by their total $Z$ to define the type means $m_0,m_{ik}$ and the mean $m_U$ of the observable $\rho^{d(S)}$ on transversals and zero elsewhere. For an observation output with counts $c_0,c_{ik}$, numerator sum $u$, and sample size $N$, put $\widehat m_0=c_0/N$, $\widehat m_{ik}=c_{ik}/N$, and $\widehat m_U=u/N$. Define relative accuracy by
--   $$\operatorname{Rel}_{\eta}(m,\widehat m)\iff(1-\eta)m\le\widehat m\le(1+\eta)m.$$
--
--   Assume `RawPhaseMeans`: the actual phase history reaches a cursor with good stored multipliers, its actual restart and observation calls succeed, $N>0$, and all the empirical means just defined satisfy $\operatorname{Rel}_{\eta}$. Then the same execution satisfies `RawPhaseEstimates`. Concretely, with $R=C_{j+1}/C_j$, the means furnish
--   $$m_0>0,\quad R>0,\quad m_U=m_0R,$$
--   $$w_{ik}>0,\quad m_{ik}>0,\quad \frac{w_{ik}m_0}{m_{ik}}=I_{j,ik},\quad \frac{I_{j,ik}}2\le I_{j+1,ik}\le2I_{j,ik}$$
--   for all distinct $i,k$, together with the same operational witnesses and relative estimates. This is the deterministic bridge from measured observables to the phase-finishing certificate.
-- source:
--   https://github.com/meelgroup/counting-matroid/blob/dd16a4628fdb095c58fe0f3dfd8e353c6e97443c/CountingMatroid/Analysis/PhaseMeanCertificate.lean#L51-L110

import Definitions.hex_23.hex_3c.Def_CountingMatroidSupport_Computation_Charged
import Definitions.hex_88.hex_78.Def_CountingMatroidSupport_Computation_Charged_Extension1
import Definitions.hex_43.hex_3e.Def_CountingMatroidSupport_Computation_Charged_Extension2
import Definitions.hex_30.hex_6e.Def_CountingMatroidSupport_Computation_Cost
import Definitions.hex_64.hex_e9.Def_CountingMatroidSupport_Computation_Cost_Extension1
import Definitions.hex_f2.hex_92.Def_CountingMatroidSupport_Computation_Dict
import Definitions.hex_5d.hex_5e.Def_CountingMatroidSupport_Computation_Heap
import Definitions.hex_b3.hex_8b.Def_CountingMatroidSupport_Computation_Machine
import Definitions.hex_c9.hex_4f.Def_CountingMatroidSupport_Computation_Machine_Extension1
import Definitions.hex_8a.hex_b6.Def_CountingMatroidSupport_Computation_Num
import Definitions.hex_5a.hex_35.Def_CountingMatroidSupport_Computation_Queue
import Definitions.hex_e3.hex_9d.Def_CountingMatroidSupport_Computation_Rand
import Definitions.hex_62.hex_f7.Def_CountingMatroidSupport_Computation_Roster
import Definitions.hex_66.hex_af.Def_CountingMatroidSupport_Computation_Slot
import Definitions.hex_63.hex_ed.Def_CountingMatroidSupport_Computation_Space
import Definitions.hex_92.hex_04.Def_CountingMatroidSupport_Computation_Std
import Definitions.hex_94.hex_bb.Def_CountingMatroid_Analysis_AnnealingPartitionDrift
import Definitions.hex_30.hex_e3.Def_CountingMatroid_Analysis_BoundedRunPhase
import Definitions.hex_47.hex_3d.Def_CountingMatroid_Analysis_BoundedRunPhaseHistory
import Definitions.hex_a6.hex_70.Def_CountingMatroid_Analysis_BoundedRunPhaseWork
import Definitions.hex_fe.hex_73.Def_CountingMatroid_Analysis_DefectPartitionPositive
import Definitions.hex_5e.hex_97.Def_CountingMatroid_Analysis_EmpiricalPhaseCertificate
import Definitions.hex_e9.hex_97.Def_CountingMatroid_Analysis_EstimateMedianResource
import Definitions.hex_da.hex_a5.Def_CountingMatroid_Analysis_FinishPhaseEmpiricalUpdate
import Definitions.hex_6b.hex_08.Def_CountingMatroid_Analysis_FinishPhaseWork
import Definitions.hex_73.hex_0c.Def_CountingMatroid_Analysis_FirstPhaseFailure
import Definitions.hex_95.hex_a7.Def_CountingMatroid_Analysis_ObservePhaseWork
import Definitions.hex_17.hex_53.Def_CountingMatroid_Analysis_PhaseChainWork
import Definitions.hex_47.hex_42.Def_CountingMatroid_Analysis_PhaseMeanCertificate
import Definitions.hex_b9.hex_5e.Def_CountingMatroid_Analysis_PhaseResourcePrimitives
import Definitions.hex_66.hex_01.Def_CountingMatroid_Analysis_RationalHeight
import Definitions.hex_c6.hex_51.Def_CountingMatroid_Analysis_RelativeObservationBounds
import Definitions.hex_7f.hex_eb.Def_CountingMatroid_Analysis_ScheduleConfidence
import Definitions.hex_4e.hex_02.Def_CountingMatroid_Analysis_ScheduleOpeningCost
import Definitions.hex_86.hex_25.Def_CountingMatroid_Analysis_ScheduleThermalSetupCost
import Definitions.hex_62.hex_59.Def_CountingMatroid_Analysis_StationaryMeanIdentities
import Definitions.hex_5a.hex_16.Def_CountingMatroid_Analysis_TransversalClassPartition
import Definitions.hex_b3.hex_3d.Def_CountingMatroid_Analysis_TransversalPartition
import Definitions.hex_80.hex_b6.Def_CountingMatroid_Analysis_TransversalProjection
import Definitions.hex_b8.hex_6f.Def_CountingMatroid_Interface_Pseudocode
import Definitions.hex_a5.hex_3f.Def_CountingMatroid_Interface_Pseudocode_Extension1
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_a8.hex_2c.Def_CountingMatroid_Model_Run
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF

namespace CountingMatroid.Analysis.BoundedRunResourceEnvelope
end CountingMatroid.Analysis.BoundedRunResourceEnvelope
namespace CountingMatroid.Analysis.BoundedRunOtherSteps
end CountingMatroid.Analysis.BoundedRunOtherSteps
namespace CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
end CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
namespace CountingMatroid.Analysis.LeastHalvingsCost
end CountingMatroid.Analysis.LeastHalvingsCost
namespace CountingMatroid.Analysis
end CountingMatroid.Analysis
namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace Arlib
end Arlib
namespace CountingMatroid.Analysis.RestartPhaseWork
end CountingMatroid.Analysis.RestartPhaseWork
namespace CountingMatroid.Analysis.BoundedRunPhase
end CountingMatroid.Analysis.BoundedRunPhase
namespace CountingMatroid.Analysis.FinishPhaseWeightsSize
end CountingMatroid.Analysis.FinishPhaseWeightsSize
namespace CountingMatroid.Analysis.BoundedRunOracleCalls
end CountingMatroid.Analysis.BoundedRunOracleCalls
namespace CountingMatroid.Analysis.ResourceBound
end CountingMatroid.Analysis.ResourceBound
namespace CountingMatroid.Interface
end CountingMatroid.Interface
namespace CountingMatroid.Analysis.TransversalRankBridge
end CountingMatroid.Analysis.TransversalRankBridge
namespace CountingMatroid.Analysis.GreedyRankCorrect
end CountingMatroid.Analysis.GreedyRankCorrect
set_option autoImplicit false

/-!
The raw phase boundary requires relative empirical errors about the normalized
operational state weights. `StationaryMeanIdentities` supplies their exact
type and annealing-observable mean identities using the classifier's
transversal reindexing. Positivity of the true ratio and drift of the ideal
multipliers are deterministic consequences of the concrete schedule and
partition sums, proved in `AnnealingPartitionDrift`. They need not be included
in an event whose probability is estimated. No stochastic estimate is asserted
by this module.
-/

namespace CountingMatroid.Analysis.PhaseMeanCertificate
end CountingMatroid.Analysis.PhaseMeanCertificate
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.PhaseMeanCertificate

open CountingMatroid.Model CountingMatroid.Program
open CountingMatroid.Analysis.RelativeObservationBounds
open CountingMatroid.Analysis.StationaryMeanIdentities

theorem CountingMatroid.Analysis.PhaseMeanCertificate.raw_phase_means_estimates (n r : ℕ) (o₁ o₂ : IndependenceOracle n)
    (p : InputParams) (hn : 0 < n) (tape : ℕ → Bool) (j : ℕ)
    (hmeans : RawPhaseMeans r o₁ o₂ tape
      (CountingMatroid.Interface.Pseudocode.setup n p) j) :
    EmpiricalPhaseCertificate.RawPhaseEstimates r o₁ o₂ tape
      (CountingMatroid.Interface.Pseudocode.setup n p) j := by sorry
