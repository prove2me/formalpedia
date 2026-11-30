-- Prove2me | Theorems.hex_5c.hex_14.Thm_Auto_aux_integral_dyadic_gaussian_term
-- name    : Auto.aux_integral_dyadic_gaussian_term
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:07:06.295892+00:00
-- url     : https://prove2.me/theorems/5c147bd9-7817-4655-a06b-e8badcbd6b4d
-- title:
--   Auto: aux integral dyadic gaussian term
-- statement:
--   The Auto construction uses the aux integral dyadic gaussian term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5952-L5966
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5952-L5966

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

theorem Auto.aux_integral_dyadic_gaussian_term
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (m : Fin 2 → ℕ) :
    (∫ v : RealPlane,
      aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v) =
      aux_gaussianDominationWeight m := by sorry
