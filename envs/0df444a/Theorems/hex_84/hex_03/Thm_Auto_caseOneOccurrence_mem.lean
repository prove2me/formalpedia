-- Prove2me | Theorems.hex_84.hex_03.Thm_Auto_caseOneOccurrence_mem
-- name    : Auto.caseOneOccurrence_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:57:33.160132+00:00
-- url     : https://prove2.me/theorems/84031507-0645-5cfe-819a-4307697d63ef
-- title:
--   Auto: case One Occurrence mem
-- statement:
--   The Auto construction uses the case One Occurrence mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4964-L4968
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4964-L4968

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

theorem Auto.caseOneOccurrence_mem (P : Multiset (SequencePair × Fin 2))
    (k : Fin P.card) : caseOneOccurrence P k ∈ P := by sorry
