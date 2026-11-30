-- Prove2me | Theorems.hex_91.hex_aa.Thm_GlobalTheory_LowestTypeDrop_cPair_sub
-- name    : GlobalTheory.LowestTypeDrop.cPair_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:28:12.249076+00:00
-- url     : https://prove2.me/theorems/91aa9dec-732b-47bf-bf4c-990f67236822
-- title:
--   Lowest Type Drop: c Pair sub
-- statement:
--   The Lowest Type Drop construction uses the c Pair sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L193-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L193-L195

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

theorem GlobalTheory.LowestTypeDrop.cPair_sub (r s i : ℕ) (hr : i ≤ r) (hs : i ≤ s) : cPair (r - i) (s - i) = cPair r s := by sorry
