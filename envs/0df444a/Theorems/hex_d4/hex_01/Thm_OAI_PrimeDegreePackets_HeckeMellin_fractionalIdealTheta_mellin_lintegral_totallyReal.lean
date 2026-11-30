-- Prove2me | Theorems.hex_d4.hex_01.Thm_OAI_PrimeDegreePackets_HeckeMellin_fractionalIdealTheta_mellin_lintegral_totallyReal
-- name    : OAI.PrimeDegreePackets.HeckeMellin.fractionalIdealTheta_mellin_lintegral_totallyReal
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-13T06:42:55.822291+00:00
-- url     : https://prove2.me/theorems/d4018c0b-5205-4bd4-963d-4d21c1331dc9
-- title:
--   OAI.PrimeDegreePackets.HeckeMellin.fractionalIdealTheta_mellin_lintegral_totallyReal: intermediate lemma from OpenAI, Equidistribution of Prime-Degree Torus Packets with Arbitrary Local Type
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.DukePrimeDegree.prime_degree_packet_measure_equidistribution_unconditional` and `OAI.DukePrimeDegree.prime_degree_packet_measures_tendsto_haar_unconditional`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Equidistribution of Prime-Degree Torus Packets with Arbitrary Local Type*, OpenAI Math Release, September 24, 2026, result family 15, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.PrimeDegreePackets.HeckeMellin.fractionalIdealTheta_mellin_lintegral_totallyReal` of [lean/OAI/NumberTheory/PrimePackets/DiscriminantBounds.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/NumberTheory/PrimePackets/DiscriminantBounds.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.PrimeDegreePackets.HeckeMellin`, with `open scoped Matrix Topology BigOperators Classical TensorProduct ENNReal`, `open MeasureTheory Filter Set Module`, `open scoped TensorProduct`, `open Set Module`, `open MeasureTheory Set`, `open scoped ENNReal`, `open IsDiscreteValuationRing IsLocalRing`, `open scoped ENNReal BigOperators`, `open MeasureTheory Set IsDiscreteValuationRing`, `open Filter`, `open scoped BigOperators Topology`, `open NumberField`, `open scoped NumberField nonZeroDivisors`, `open scoped BigOperators ArithmeticFunction.zeta`, `open Finset`, `open scoped BigOperators Classical ArithmeticFunction.Moebius`, `open Finset Nat ArithmeticFunction BoundingSieve`, `open scoped BigOperators Classical`, `open Finset Nat`, `open scoped BigOperators`, `open Filter Topology`, `open scoped nonZeroDivisors`, `open Ideal NumberField Finset UniqueFactorizationMonoid`, `open Filter Set Topology NumberField`, `open scoped Matrix Topology BigOperators Classical TensorProduct ENNReal NumberField Pointwise nonZeroDivisors`, `open MeasureTheory Filter Set Module NumberField FractionalIdeal Topology TopologicalSpace`, `open Filter Set Topology`, `open scoped Matrix Topology BigOperators Classical TensorProduct ENNReal NumberField Pointwise nonZeroDivisors RealInnerProductSpace`, `open MeasureTheory Filter Set Module NumberField FractionalIdeal Topology TopologicalSpace Matrix`, `open MeasureTheory Filter Set Module TopologicalSpace`, `open MeasureTheory Filter Set`, `open scoped BigOperators Topology ENNReal`, `open scoped BigOperators Topology ENNReal Classical`, `open scoped BigOperators Topology ENNReal Classical Matrix Matrix.Norms.Elementwise`, `open scoped BigOperators Topology ENNReal Classical Matrix Matrix.Norms.Elementwise Pointwise`, `open scoped BigOperators Topology ENNReal Classical Matrix Pointwise`, `open scoped BigOperators Topology ENNReal Classical Matrix`, `open MeasureTheory ProbabilityTheory Filter Set`, `open Set Filter`, `open scoped Topology`, `open scoped Classical`, `open scoped Topology ENNReal Classical`, `open scoped ENNReal Classical`, `open MeasureTheory Set Topology UniformSpace TopologicalSpace`, `open scoped ENNReal Topology`, `open MeasureTheory Filter Set Matrix`, `open scoped Topology Classical`, `open scoped Matrix Classical`, `open scoped Topology Classical Matrix`, `open scoped Classical Pointwise`, `open scoped Topology Classical ENNReal`, `open scoped Matrix Topology Classical`, `open MeasureTheory ProbabilityTheory Set Filter`, `open scoped Matrix Topology Classical ENNReal ProbabilityTheory`, `open scoped ENNReal ProbabilityTheory`, `open Set Filter Topology`, `open Set Filter Topology MeasureTheory`, `open MeasureTheory Set Filter Topology`, `open MeasureTheory ProbabilityTheory Set Filter Topology`, `open scoped Matrix ENNReal NNReal ProbabilityTheory`, `open MeasureTheory`, `open scoped BigOperators ENNReal`, `open NumberField Finset`, `open NumberField Filter Set Topology`, `open MeasureTheory ProbabilityTheory Matrix`, `open scoped Classical BigOperators ENNReal`, `open MeasureTheory Set Filter Topology Module`, `open scoped BigOperators SchwartzMap`, `open MeasureTheory Set Filter Topology Module WithLp`, `open scoped BigOperators SchwartzMap ZeroAtInfty`, `open scoped FourierTransform`, `open scoped BigOperators SchwartzMap FourierTransform`, `open scoped BigOperators FourierTransform`, `open MeasureTheory Set Filter Topology Module WithLp Asymptotics`, `open Module WithLp MeasureTheory`, `open scoped BigOperators Matrix`, `open Module MeasureTheory`, `open MeasureTheory Module WithLp`, `open scoped BigOperators NumberField nonZeroDivisors ENNReal`, `open Complex Set Metric Filter`, `open Complex Set Metric Filter MeromorphicOn`, `open scoped Topology ComplexConjugate`, `open MeasureTheory Set Filter`, `open scoped ENNReal BigOperators Topology`, `open MeasureTheory Set Module`, `open scoped BigOperators ENNReal NumberField nonZeroDivisors`, `open scoped BigOperators ENNReal NumberField nonZeroDivisors Topology`, `open Set`, `open Filter Set Module MeasureTheory`, `open scoped Topology NumberField`, `open Filter Set Module MeasureTheory WithLp`, `open scoped Topology NumberField BigOperators nonZeroDivisors`, `open scoped Topology NumberField BigOperators nonZeroDivisors ComplexConjugate`, `open MeasureTheory Set Filter Module WithLp`, `open scoped Topology BigOperators NumberField nonZeroDivisors`, `open Complex Set Filter Module`, `open Complex`, `open Complex Set Filter`, `open scoped Topology NumberField ComplexConjugate`, `open scoped Topology NumberField ComplexConjugate Classical`, `open Filter Set Topology Module`, `open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace`, `open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter`, `open scoped Matrix Topology Classical ENNReal NNReal ProbabilityTheory`, `open scoped Matrix Topology Classical ENNReal`, `open scoped Topology ENNReal`, `open scoped Matrix Topology ENNReal ProbabilityTheory`, `open scoped Topology ENNReal CompactlySupported`, `open MeasureTheory Set Filter TopologicalSpace`, `open Module Set Matrix MeasureTheory Filter`, `open scoped NumberField`, `open CategoryTheory Module`, `open MeasureTheory Module Set Filter`, `open scoped BigOperators ENNReal RealInnerProductSpace`, `open Module Matrix`, `open scoped NumberField BigOperators`, `open Module MeasureTheory Set WithLp`, `open scoped NumberField BigOperators ENNReal`, `open ThetaConstruction`):
--
--   ```lean
--   theorem fractionalIdealTheta_mellin_lintegral_totallyReal {d : ℕ} {K : Type*}
--       [Field K] [NumberField K] [NumberField.IsTotallyReal K]
--       (σ : OrderedEmbeddings (d+1) K) (hn : finrank ℚ K = d+1)
--        (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
--       {S : Set (LogCoordinates d)} (hS : IsAddFundamentalDomain (orderedLogSubgroup σ ⊤) S volume)
--       {s : ℝ} (hs : 0 < s) :
--       (∫⁻ t in Ioi 0, ENNReal.ofReal (t^((d+1 : ℝ)*s/2-1)) *
--         ∫⁻ u in S, ENNReal.ofReal ((normalizedTheta
--           (logScaledLattice (fullLatticeEuclideanBasis (fractionalIdealFullLattice hn I) σ hn)
--             (restoredLogCoordinates u)) t-1).re)) =
--         2 * ENNReal.ofReal (realHeckeFactor (d+1) s * (FractionalIdeal.absNorm I.val : ℝ)^(-s)) *
--           ∑' J : integralIdealClassFiber I,
--             ENNReal.ofReal ((FractionalIdeal.absNorm J.1.val : ℝ)^(-s))
--   ```
--
--   **Definitions.** The statement is written with `OAI.PrimeDegreePackets.fractionalIdealFullLattice`, `OAI.PrimeDegreePackets.fullLatticeEuclideanBasis`, `OAI.PrimeDegreePackets.orderedLogSubgroup`, `OAI.PrimeDegreePackets.restoredLogCoordinates` and `OAI.PrimeDegreePackets.ThetaConstruction.logScaledLattice` (definitions bundle `OAIQ244Duke011` of this split); `OAI.PrimeDegreePackets.integralIdealClassFiber` and `OAI.PrimeDegreePackets.HeckeMellin.realHeckeFactor` (definitions bundle `OAIQ244Duke012` of this split); `OAI.PrimeDegreePackets.ThetaConstruction.normalizedTheta` (definitions bundle `OAIQ244Duke023` of this split); `OAI.PrimeDegreePackets.LogCoordinates` and `OAI.PrimeDegreePackets.OrderedEmbeddings` (the published bundle `Def_DukePrimeDegree`).
--
--   **Used by.** The proofs of `OAI.PrimeDegreePackets.HeckeMellin.completedIdealClassXi_eq`, `OAI.PrimeDegreePackets.HeckeMellin.completedThetaXi_conj_totallyReal`, `OAI.PrimeDegreePackets.HeckeMellin.completedThetaXi_eq_totallyReal`, `OAI.PrimeDegreePackets.HeckeMellin.completedThetaXi_functionalEquation_totallyReal`, `OAI.PrimeDegreePackets.HeckeMellin.dedekindXiZeros_ne_one_totallyReal`, `OAI.PrimeDegreePackets.HeckeMellin.dedekindXiZeros_ne_zero_totallyReal`, `OAI.PrimeDegreePackets.HeckeMellin.idealThetaMellin_normalized_real` and `OAI.PrimeDegreePackets.HeckeMellin.idealThetaXi_reflection_totallyReal` of this split import it.
-- source:
--   OpenAI, Equidistribution of Prime-Degree Torus Packets with Arbitrary Local Type, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 15; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Equidistribution-of-Prime-Degree-Torus-Packets-with-Arbitrary-Local-Type-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/NumberTheory/PrimePackets/DiscriminantBounds.lean (declaration OAI.PrimeDegreePackets.HeckeMellin.fractionalIdealTheta_mellin_lintegral_totallyReal)

import Mathlib
import Definitions.hex_cf.hex_53.Def_DukePrimeDegree
import Definitions.hex_a9.hex_2e.Def_OAIQ244Duke023

section

attribute [-instance] _root_.OAI.DukePrimeDegree.instFintypeCyclicSubgroups _root_.OAI.DukePrimeDegree.specialLinear_secondCountable _root_.OAI.DukePrimeDegree.upperRootTransverse_secondCountable _root_.OAI.PrimeDegreePackets.instSecondCountableTopologyLeafTestSpace _root_.OAI.PrimeDegreePackets.rootSliceSecondCountable _root_.ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotModule _root_.ValuationTheory.DiscreteValuationField.DVF.valuationSubring.commRing _root_.ValuationTheory.DiscreteValuationField.DVF.valuationSubring.isLocalRing _root_.CyclicCohomology.binaryCoefficientFamilyCommGroup _root_.AbsoluteValue.ostrowski_withAbsCharZero _root_.AbsoluteValue.withAbsAlgebra_isAlgebraic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
open scoped Matrix Topology BigOperators Classical TensorProduct ENNReal
open MeasureTheory Filter Set Module
universe u
open scoped TensorProduct
open Set Module
open MeasureTheory Set
open scoped ENNReal
open IsDiscreteValuationRing IsLocalRing
open scoped ENNReal BigOperators
open MeasureTheory Set IsDiscreteValuationRing
open Filter
open scoped BigOperators Topology
open NumberField
open scoped NumberField nonZeroDivisors
open scoped BigOperators ArithmeticFunction.zeta
open Finset
open scoped BigOperators Classical ArithmeticFunction.Moebius
open Finset Nat ArithmeticFunction BoundingSieve
open scoped BigOperators Classical
open Finset Nat
open scoped BigOperators
open Filter Topology
open scoped nonZeroDivisors
open Ideal NumberField Finset UniqueFactorizationMonoid
open Filter Set Topology NumberField
open scoped Matrix Topology BigOperators Classical TensorProduct ENNReal NumberField Pointwise nonZeroDivisors
open MeasureTheory Filter Set Module NumberField FractionalIdeal Topology TopologicalSpace
open Filter Set Topology
open scoped Matrix Topology BigOperators Classical TensorProduct ENNReal NumberField Pointwise nonZeroDivisors RealInnerProductSpace
open MeasureTheory Filter Set Module NumberField FractionalIdeal Topology TopologicalSpace Matrix
open MeasureTheory Filter Set Module TopologicalSpace
open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal
open scoped BigOperators Topology ENNReal Classical
open scoped BigOperators Topology ENNReal Classical Matrix Matrix.Norms.Elementwise
open scoped BigOperators Topology ENNReal Classical Matrix Matrix.Norms.Elementwise Pointwise
open scoped BigOperators Topology ENNReal Classical Matrix Pointwise
open scoped BigOperators Topology ENNReal Classical Matrix
open MeasureTheory ProbabilityTheory Filter Set
open Set Filter
open scoped Topology
open scoped Classical
open scoped Topology ENNReal Classical
open scoped ENNReal Classical
open MeasureTheory Set Topology UniformSpace TopologicalSpace
open scoped ENNReal Topology
open MeasureTheory Filter Set Matrix
open scoped Topology Classical
open scoped Matrix Classical
open scoped Topology Classical Matrix
open scoped Classical Pointwise
open scoped Topology Classical ENNReal
open scoped Matrix Topology Classical
open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix Topology Classical ENNReal ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open Set Filter Topology
open Set Filter Topology MeasureTheory
open MeasureTheory Set Filter Topology
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix ENNReal NNReal ProbabilityTheory
open MeasureTheory
open scoped BigOperators ENNReal
open NumberField Finset
open NumberField Filter Set Topology
open MeasureTheory ProbabilityTheory Matrix
open scoped Classical BigOperators ENNReal
open MeasureTheory Set Filter Topology Module
open scoped BigOperators SchwartzMap
open MeasureTheory Set Filter Topology Module WithLp
open scoped BigOperators SchwartzMap ZeroAtInfty
open scoped FourierTransform
open scoped BigOperators SchwartzMap FourierTransform
open scoped BigOperators FourierTransform
open MeasureTheory Set Filter Topology Module WithLp Asymptotics
open Module WithLp MeasureTheory
open scoped BigOperators Matrix
open Module MeasureTheory
open MeasureTheory Module WithLp
open scoped BigOperators NumberField nonZeroDivisors ENNReal
open Complex Set Metric Filter
open Complex Set Metric Filter MeromorphicOn
open scoped Topology ComplexConjugate
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
open MeasureTheory Set Module
open scoped BigOperators ENNReal NumberField nonZeroDivisors
open scoped BigOperators ENNReal NumberField nonZeroDivisors Topology
open Set
open Filter Set Module MeasureTheory
open scoped Topology NumberField
open Filter Set Module MeasureTheory WithLp
open scoped Topology NumberField BigOperators nonZeroDivisors
open scoped Topology NumberField BigOperators nonZeroDivisors ComplexConjugate
open MeasureTheory Set Filter Module WithLp
open scoped Topology BigOperators NumberField nonZeroDivisors
open Complex Set Filter Module
open Complex
open Complex Set Filter
open scoped Topology NumberField ComplexConjugate
open scoped Topology NumberField ComplexConjugate Classical
open Filter Set Topology Module
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped Matrix Topology Classical ENNReal NNReal ProbabilityTheory
open scoped Matrix Topology Classical ENNReal
open scoped Topology ENNReal
open scoped Matrix Topology ENNReal ProbabilityTheory
open scoped Topology ENNReal CompactlySupported
open MeasureTheory Set Filter TopologicalSpace
open Module Set Matrix MeasureTheory Filter
open scoped NumberField
open CategoryTheory Module
open MeasureTheory Module Set Filter
open scoped BigOperators ENNReal RealInnerProductSpace
open Module Matrix
open scoped NumberField BigOperators

open Module MeasureTheory Set WithLp
open scoped NumberField BigOperators ENNReal

namespace PrimeDegreePackets.HeckeMellin
open ThetaConstruction

theorem fractionalIdealTheta_mellin_lintegral_totallyReal {d : ℕ} {K : Type*}
    [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (σ : OrderedEmbeddings (d+1) K) (hn : finrank ℚ K = d+1)
     (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {S : Set (LogCoordinates d)} (hS : IsAddFundamentalDomain (orderedLogSubgroup σ ⊤) S volume)
    {s : ℝ} (hs : 0 < s) :
    (∫⁻ t in Ioi 0, ENNReal.ofReal (t^((d+1 : ℝ)*s/2-1)) *
      ∫⁻ u in S, ENNReal.ofReal ((normalizedTheta
        (logScaledLattice (fullLatticeEuclideanBasis (fractionalIdealFullLattice hn I) σ hn)
          (restoredLogCoordinates u)) t-1).re)) =
      2 * ENNReal.ofReal (realHeckeFactor (d+1) s * (FractionalIdeal.absNorm I.val : ℝ)^(-s)) *
        ∑' J : integralIdealClassFiber I,
          ENNReal.ofReal ((FractionalIdeal.absNorm J.1.val : ℝ)^(-s)) := by
  sorry

end PrimeDegreePackets.HeckeMellin
end
end

end OAI
end
