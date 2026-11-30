-- Prove2me | Theorems.hex_5f.hex_98.Thm_Auto_aux_dyadic_gaussian_pair_summable
-- name    : Auto.aux_dyadic_gaussian_pair_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:23:25.789352+00:00
-- url     : https://prove2.me/theorems/5f98b35c-41ce-50eb-a5a5-036b3054235f
-- title:
--   Auto: aux dyadic gaussian pair summable
-- statement:
--   The Auto construction uses the aux dyadic gaussian pair summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5539-L5591
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5539-L5591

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

theorem Auto.aux_dyadic_gaussian_pair_summable
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (v : RealPlane) :
    Summable (fun m : Fin 2 → ℕ =>
      aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v) := by sorry
