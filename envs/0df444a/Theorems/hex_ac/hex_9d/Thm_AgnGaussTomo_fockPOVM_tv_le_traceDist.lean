-- Prove2me | Theorems.hex_ac.hex_9d.Thm_AgnGaussTomo_fockPOVM_tv_le_traceDist
-- name    : AgnGaussTomo.fockPOVM_tv_le_traceDist
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T20:57:00.770781+00:00
-- url     : https://prove2.me/theorems/ac9d3c9e-04ef-5d0b-bc64-da6f1dddb636
-- title:
--   A Fock POVM contracts trace distance to total variation
-- statement:
--   For any two density operators on a Hilbert space with a specified orthonormal basis and any POVM with measurable outcomes, the total variation distance between its two Born laws is at most half the trace norm of the difference of the density operators. Total variation is the supremum over measurable events. This gives the contamination guarantee needed to apply a classical robust estimator after a heterodyne measurement on an arbitrary input state.
-- source:
--   Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, STOC 2027 submission #1480, Appendix A.2.1, printed p. 69 (PDF p. 72), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1480.pdf . First step of the proof of Theorem 3.2, generalized from heterodyne detection to any Fock POVM. The statement uses the published Born-law, nuclear trace norm and total-variation definitions.

import Mathlib
import Definitions.hex_c2.hex_32.Def_BosonicLearn_FockPOVM
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
open MeasureTheory
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State NuclearExpansion traceSize)
open BosonicLearn MarkovChainCLT
open scoped ENNReal ComplexOrder

namespace AgnGaussTomo

theorem fockPOVM_tv_le_traceDist {I O : Type} [DecidableEq I] [MeasurableSpace O]
    (P : FockPOVM I O) (ρ σ : State I) :
    ENNReal.ofReal (tvDist (P.law ρ.coefficients) (P.law σ.coefficients)) ≤
      traceDist ρ.coefficients σ.coefficients := by sorry

end AgnGaussTomo
