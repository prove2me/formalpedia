-- Prove2me | Theorems.hex_ab.hex_ea.Thm_GlobalTheory_StdPairLoc_haarO_isAddHaar
-- name    : GlobalTheory.StdPairLoc.haarO_isAddHaar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:34:28.682358+00:00
-- url     : https://prove2.me/theorems/abeacbad-b47a-57f3-b121-3a9119d29a05
-- title:
--   Std Pair Loc: haar O is Add Haar
-- statement:
--   The Std Pair Loc construction uses the haar O is Add Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarOIsAddHaar.lean#L70-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarOIsAddHaar.lean#L70-L70

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdPairLoc
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.StdPairLoc.haarO_isAddHaar (v : Pl F) : (haarO v).IsAddHaarMeasure := by sorry
