-- Prove2me | Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
-- name    : Kyprianou.Ch06.Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:43:37.955161+00:00
-- url     : https://prove2.me/theorems/a5ee5f1e-39ea-5d73-8a87-011165748bfd
-- title:
--   Non-compound-Poisson real Levy process has no fixed-level atom at almost every positive time
-- statement:
--   Use the characteristic triplet. If Gaussian variance is positive, a Gaussian convolution is atomless. If the Levy measure is infinite, the Wiener atom bound and the vanishing Cesaro mean of the squared characteristic function imply fixed-time atomlessness. For finite activity, a compound Poisson comparison has nonzero physical drift unless the process is compound Poisson; the proved nonzero-drift exceptional-time theorem then applies. The zero-intensity deterministic case follows from nonzero drift.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X) (x : Real) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))), P {w | X r.toNNReal w = x} = 0 := by
  sorry
