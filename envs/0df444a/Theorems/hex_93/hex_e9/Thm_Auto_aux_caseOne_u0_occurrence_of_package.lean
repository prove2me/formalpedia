-- Prove2me | Theorems.hex_93.hex_e9.Thm_Auto_aux_caseOne_u0_occurrence_of_package
-- name    : Auto.aux_caseOne_u0_occurrence_of_package
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:47:02.784738+00:00
-- url     : https://prove2.me/theorems/93e9fa65-a050-5d9d-af25-769d9c4bb224
-- title:
--   Auto: aux case One u0 occurrence of package
-- statement:
--   The orientation-zero five-slot occurrence estimate with its dyadic loss obtained
--   directly from a member of an H-kernel Gaussian package.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4534-L4615
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4534-L4615

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_caseOne_u0_occurrence_of_package {n : ℕ}
    (γ : GeometricParameters n) (_hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hpositive : 0 < ι.1.1)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (hqu : q.2 = 0)
    (lambda : ℝ)
    (hlambda : lambda = (2 : ℝ) ^ ι.1.1 *
      γ.scales i 1 (j + (geometricDelta γ : ℤ))) (w0 w1 : ℝ) :
    (∫ p : ℝ, min 1 (lambda⁻¹ * |p|) *
      (scaledBracketBumpReal 2 lambda w0 +
        scaledBracketBumpReal 2 lambda (w0 + p)) *
      scaledBracketBump 2 (q.1 0 j) (-w1 - p) *
      scaledBracketBump 2 (q.1 1 j) (w1 - p)) ≤
      16 * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
        max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
          (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
            C_twoBumpEstimate (3 / 2) (3 / 2)) *
          ∑ r : Fin 5,
            aux_caseOneExactSlotTerm
              (fun k => (2 : ℝ) ^ ι.1.1 *
                γ.scales i 1 (k + (geometricDelta γ : ℤ))) q j
              (w0 - w1, w0 + w1) r := by sorry
