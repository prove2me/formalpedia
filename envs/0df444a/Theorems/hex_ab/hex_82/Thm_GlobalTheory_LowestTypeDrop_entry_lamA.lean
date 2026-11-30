-- Prove2me | Theorems.hex_ab.hex_82.Thm_GlobalTheory_LowestTypeDrop_entry_lamA
-- name    : GlobalTheory.LowestTypeDrop.entry_lamA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:40:23.682136+00:00
-- url     : https://prove2.me/theorems/ab82801e-b0dc-5f5e-86be-a80fd990cae4
-- title:
--   Lowest Type Drop: entry lam A
-- statement:
--   The Lowest Type Drop construction uses the entry lam A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L233-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L233-L241

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypeDrop

theorem GlobalTheory.LowestTypeDrop.entry_lamA (al be ga de : List ℚ) (e : ℚ) (he : e ∈ al ++ be ∨ e ∈ ga ++ de) :
    ∃ a, lamA al be ga de a = e := by sorry
