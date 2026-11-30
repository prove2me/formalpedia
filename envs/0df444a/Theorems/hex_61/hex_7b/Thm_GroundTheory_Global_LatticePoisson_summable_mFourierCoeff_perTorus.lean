-- Prove2me | Theorems.hex_61.hex_7b.Thm_GroundTheory_Global_LatticePoisson_summable_mFourierCoeff_perTorus
-- name    : GroundTheory.Global.LatticePoisson.summable_mFourierCoeff_perTorus
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T00:28:10.463984+00:00
-- url     : https://prove2.me/theorems/617b312e-8610-43a0-90e6-e4030629b69a
-- title:
--   Lattice Poisson: summable m Fourier Coeff per Torus
-- statement:
--   The Lattice Poisson construction uses the summable m Fourier Coeff per Torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/LatticePoisson.lean#L264-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/LatticePoisson.lean#L264-L271

import Mathlib
import Definitions.hex_53.hex_22.Def_GroundTheory_GlobalFields_TateThesis_LatticePoissonBasic
import Definitions.hex_03.hex_9b.Def_GroundTheory_GlobalFields_TateThesis_LatticePoisson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open MeasureTheory Module Set Filter Topology
open scoped RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
open GroundTheory.Global.LatticePoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L)
variable [MeasurableSpace E] [BorelSpace E]
omit [DecidableEq ι]

theorem GroundTheory.Global.LatticePoisson.summable_mFourierCoeff_perTorus (f : 𝓢(E, ℂ)) :
    Summable (UnitAddTorus.mFourierCoeff (perTorus b f)) := by sorry
