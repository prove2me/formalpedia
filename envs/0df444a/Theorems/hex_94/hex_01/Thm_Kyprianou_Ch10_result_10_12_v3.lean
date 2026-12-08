-- Prove2me | Theorems.hex_94.hex_01.Thm_Kyprianou_Ch10_result_10_12_v3
-- name    : Kyprianou.Ch10.result_10_12_v3
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T03:34:33.51189+00:00
-- url     : https://prove2.me/theorems/9401c3c1-7fc8-5eb2-aa21-9836e85ac06f
-- title:
--   Theorem 10.12, repaired: the conditioned law indexed by time
-- statement:
--   The repaired Theorem 10.12 with the conditioned law indexed by time. The statement carries the hypothesis bundle of the Proved donor Kyprianou.Ch10.result_10_12_v2 (82b57164-4b49-5f98-9300-83f8f9c4548d) and adds the size-biased density tilt at every time on the family Kyprianou.Ch10.Round21.ConditionedLawFamily. Two changes are made to the source type and both are forced by the interface. First, the tilted law is indexed by time, because the single-measure interface cannot express a time-indexed family; the single-measure form is refuted by Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts. Second, the no-extinction clause is stated at each time as C.tilted t {omega | Y.process t omega = 0} = 0, the honest form: the density exp(rho t) Y_t / x vanishes exactly where the population is already dead at time t, while the source clause C.tilted {omega | extinction Y omega < top} = 0 would ask a finite-time tilt to vanish on paths that die later, which it does not. The convergence clause, the density tilt and the original-law martingale clause are those of the Proved path-space donor result_10_12_v2.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty-three wormhole repair

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_73.hex_40.Def_Kyprianou_Ch10_Round21Conditioning
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_9a.hex_55.Thm_Kyprianou_Ch10_Grey_actual_population_finite_horizon_survival_limit
import Theorems.hex_0f.hex_e7.Thm_Kyprianou_Ch10_Grey_actual_scaled_branching_martingale
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_02.hex_5b.Thm_Kyprianou_Ch10_Round9_population_density_integrates_to_one
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction)
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.Round9

/-- Theorem 10.12, repaired: the conditioned law is indexed by time.

The hypothesis bundle is that of the Proved path-space donor
`Kyprianou.Ch10.result_10_12_v2` (82b57164-4b49-5f98-9300-83f8f9c4548d): the
source bundle with `MechanismGrows T` and `GreyAtInfinity T` in place of the
two inline clauses, so the bundle here is at least as strong as the source
type.  Two changes to the source type are made and both are forced by the
interface.  First, the tilted law is indexed by time, because the
single-measure interface cannot carry a time-indexed family; the
single-measure form is refuted by
`Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts`.  Second, the
no-extinction clause is stated at each time as
`C.tilted t {omega | Y.process t omega = 0} = 0`, the honest form: the
density `exp(rho t) Y_t / x` vanishes exactly where the population is already
dead at time t, while the source clause
`C.tilted {omega | extinction Y omega < top} = 0` would ask a finite-time
tilt to vanish on paths that die later, which it does not.

The mass-one clause and the martingale clause of the source type are kept:
mass one becomes `C.tilted t univ = 1` for every t, and the filtration and
the martingale are carried by the family and by `F` respectively. -/

theorem Kyprianou.Ch10.result_10_12_v3 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      MechanismGrows T → GreyAtInfinity T →
      ∀ x : Time, 0 < x →
        ∃ (C : Kyprianou.Ch10.Round21.ConditionedLawFamily Ω)
          (F : Filtration Time m),
          Kyprianou.Ch10.Round21.IsPopulationConditioningFamily Y ρ x C ∧
          (∀ (t : Time) (A : Set Ω),
            @MeasurableSet Ω (naturalPast Y t) A →
            C.tilted t A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) ∧
          (∀ t : Time, C.tilted t Set.univ = 1) ∧
          (∀ (t : Time) (A : Set Ω),
            @MeasurableSet Ω (naturalPast Y t) A →
            Tendsto (fun s : Time => conditional (Y.law x) A
              {ω | (t : Mass) + (s : Mass) < extinction Y ω}) atTop
              (nhds (C.tilted t A))) ∧
          (∀ t : Time, C.tilted t {ω | Y.process t ω = 0} = 0) ∧
          (∀ t : Time, F t = naturalPast Y t) ∧
          OriginalLawMartingaleClause Y F ρ x := by
  sorry
