-- Prove2me | Theorems.hex_5a.hex_c3.Thm_Auto_aux_caseOne_u0_occurrence
-- name    : Auto.aux_caseOne_u0_occurrence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:46:01.451131+00:00
-- url     : https://prove2.me/theorems/5ac37c05-4298-47ad-863d-360c209aef1e
-- title:
--   Auto: aux case One u0 occurrence
-- statement:
--   Full orientation-zero occurrence estimate in the common five-slot case-one package.
--   This is the analytic input used before summing the six H-kernel occurrences.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4340-L4528
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4340-L4528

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

theorem Auto.aux_caseOne_u0_occurrence (d : ℕ) (lam : ℤ → ℝ)
    (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (j : ℤ) (w0 w1 : ℝ)
    (hu : q.2 = 0)
    (hscale0 : q.1 0 j / lam j ≤ Real.rpow 2 (-(d : ℝ)))
    (hscale1 : q.1 1 j / lam j ≤ Real.rpow 2 (-(d : ℝ))) :
    (∫ p : ℝ, min 1 ((lam j)⁻¹ * |p|) *
      (scaledBracketBumpReal 2 (lam j) w0 +
        scaledBracketBumpReal 2 (lam j) (w0 + p)) *
      scaledBracketBump 2 (q.1 0 j) (-w1 - p) *
      scaledBracketBump 2 (q.1 1 j) (w1 - p)) ≤
      16 * Real.rpow 2 (-((d : ℝ) / 2)) *
        max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
          (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
            C_twoBumpEstimate (3 / 2) (3 / 2)) *
          ∑ r : Fin 5, aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) r := by sorry
