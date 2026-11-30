-- Prove2me | Theorems.hex_80.hex_cd.Thm_Formalism_MainNotions_IsotypicCorollary_goodPartRank_of_corollary
-- name    : Formalism.MainNotions.IsotypicCorollary.goodPartRank_of_corollary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:46:00.916212+00:00
-- url     : https://prove2.me/theorems/80cdafbb-e07c-50f4-967a-5cab429bc041
-- title:
--   Isotypic Corollary: good Part Rank of corollary
-- statement:
--   The Isotypic Corollary construction uses the good Part Rank of corollary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/IsotypicCorollary.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/IsotypicCorollary.lean#L33-L33

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_7a.hex_d4.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_FreeFamilyOfLeavesAndAdmissible
import Definitions.hex_38.hex_2f.Def_Formalism_SharpRestriction_Divisibility_IsotypicCorollary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.IsotypicCorollary
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable (D : D7)

theorem Formalism.MainNotions.IsotypicCorollary.goodPartRank_of_corollary (h : Stmt D) (C : NChoice D) : ThetaNormsAndLinks.EqualGoodMultiplicities D C := by sorry
