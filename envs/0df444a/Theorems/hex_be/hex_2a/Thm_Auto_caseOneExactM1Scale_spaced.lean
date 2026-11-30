-- Prove2me | Theorems.hex_be.hex_2a.Thm_Auto_caseOneExactM1Scale_spaced
-- name    : Auto.caseOneExactM1Scale_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:48:55.306816+00:00
-- url     : https://prove2.me/theorems/be2ae749-714d-5953-bc88-53e3baad083e
-- title:
--   Auto: case One Exact M1 Scale spaced
-- statement:
--   The Auto construction uses the case One Exact M1 Scale spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4991-L4998
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4991-L4998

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

theorem Auto.caseOneExactM1Scale_spaced (q : SequencePair × Fin 2)
    (hq : ∀ r : Fin 2, SpacedSequence (q.1 r)) :
    SpacedSequence (caseOneExactM1Scale q) := by sorry
