-- Prove2me | Theorems.hex_6a.hex_c0.Thm_Auto_aux_dyadic_gaussian_term_measurable
-- name    : Auto.aux_dyadic_gaussian_term_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:02:18.387365+00:00
-- url     : https://prove2.me/theorems/6ac09188-866b-5d5c-974c-7ad13950dc3c
-- title:
--   Auto: aux dyadic gaussian term measurable
-- statement:
--   The Auto construction uses the aux dyadic gaussian term measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5921-L5933
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5921-L5933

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

theorem Auto.aux_dyadic_gaussian_term_measurable
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (m : Fin 2 → ℕ) :
    Measurable (fun v : RealPlane =>
      aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v) := by sorry
