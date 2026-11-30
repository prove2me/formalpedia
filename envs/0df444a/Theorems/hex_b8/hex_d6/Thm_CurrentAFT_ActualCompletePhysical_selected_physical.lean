-- Prove2me | Theorems.hex_b8.hex_d6.Thm_CurrentAFT_ActualCompletePhysical_selected_physical
-- name    : CurrentAFT.ActualCompletePhysical.selected_physical
-- status  : Open
-- author  : @BoomShaKaLaaaKa
-- created : 2026-11-14T21:07:39.495822+00:00
-- url     : https://prove2.me/theorems/b8d61a8e-8c8a-411e-bc9d-034257b00b53
-- title:
--   Exact selected complete physical-response polynomial
-- statement:
--   For every security parameter, primary and body arities, order at least two, integer queue, tagged selection, bijective role-to-body layout, and canonical local kernel, the selected complete physical generating polynomial equals the background evaluation of the fixed-queue background multiplied by the normalized joint response plus the selected defect. The equality retains the actual finite public-permutation average and uses the original physical output mass.
-- source:
--   Original public theorem selected_physical from CurrentAFT/ActualCompletePhysical.lean. Its complete proof and all required mathematical helpers are extracted from the original Lean syntax/kernel dependency graph. This theorem node splits the existing full Gaussian-with-numerics proof into two independently checked packages, retaining the exact original target metadata.

import Definitions.hex_08.hex_8b.Def_InfoLossLAR_NativeBundle_12
import Mathlib
open CurrentAFT
open AFT AFT.RepresentedPolynomial ActualBlockFock TaggedSelection ControlCoordinates
  LocalCoefficientFamily GradedControlAlgebra CycleRootExpansion ActualLayouts
  ActualRootDefectPhysical RootActualOutputPolynomial RootIndependentSelectedPhysical
  PhysicalPolynomialAverages LocalReferenceEnergy ActualFockBound ActualRootFamily
  ConditionalHistogramMean UniformTaggedOutput CompleteRaisingEvaluation ActualCycleMeanMGF
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CurrentAFT.ActualCompletePhysical.finDecEq
attribute [local instance] CurrentAFT.ActualCompletePhysical.sumDecEq
attribute [local instance] CurrentAFT.ActualCompletePhysical.vertexDecEq
attribute [local irreducible] CurrentAFT.Parameters.base CurrentAFT.Parameters.bodySize CurrentAFT.Parameters.dimension CurrentAFT.Parameters.legCount

theorem _root_.CurrentAFT.ActualCompletePhysical.selected_physical {security r s : ℕ} (order : ℕ) (horder : 2 ≤ order)
    (queue : ℤ) (selection : _root_.CurrentAFT.TaggedSelection.Selection security r s)
    (layout : _root_.CurrentAFT.ConditionalHistogramMean.RoleIndex security ≃ _root_.CurrentAFT.ActualCycleMeanMGF.BodyIndex security)
    (kernel : _root_.CurrentAFT.ControlCoordinates.canonicalKernels (_root_.CurrentAFT.ProposalPrimary.primaryLaw security) (_root_.CurrentAFT.ActualControls.bodyReference security) r s) :
    _root_.CurrentAFT.TruncatedOutput.quotientMap order
      (_root_.CurrentAFT.CycleRootExpansion.expectationLinear (_root_.AFT.FiniteDist.uniform (Equiv.Perm (_root_.CurrentAFT.ActualCycleMeanMGF.BodyIndex security)))
        (fun permutation => _root_.AFT.RepresentedPolynomial.centeredGeneratingLinear (_root_.CurrentAFT.LocalReferenceEnergy.uniformReference security).weight
          (_root_.CurrentAFT.TaggedOutputFock.outputMass security r s selection layout queue permutation kernel.val))) =
      _root_.CurrentAFT.BackgroundEvaluation.evaluation security order
        (_root_.CurrentAFT.ActualBackground.fixedQueueBackground security order horder queue *
          (_root_.CurrentAFT.CompleteRaisingEvaluation.normalizedJoint security order (by omega) kernel +
            _root_.CurrentAFT.ActualRootDefect.selectedDefect order (by omega) queue selection (_root_.CurrentAFT.ActualLayouts.blockLayout layout) kernel)) := by sorry
