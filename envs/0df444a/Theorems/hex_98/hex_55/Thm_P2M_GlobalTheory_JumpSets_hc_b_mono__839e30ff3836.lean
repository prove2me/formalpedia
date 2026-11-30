-- Prove2me | Theorems.hex_98.hex_55.Thm_P2M_GlobalTheory_JumpSets_hc_b_mono__839e30ff3836
-- name    : P2M_GlobalTheory_JumpSets_hc_b_mono__839e30ff3836
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:09:13.585056+00:00
-- url     : https://prove2.me/theorems/9855eb82-8ebc-55c0-b375-bb9af22368d0
-- title:
--   P2 M Global Theory Jump Sets hc b mono  839e30ff3836: P2 M Global Theory Jump Sets hc b mono  839e30ff3836
-- statement:
--   The P2 M Global Theory Jump Sets hc b mono  839e30ff3836 construction uses the P2 M Global Theory Jump Sets hc b mono  839e30ff3836 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L87-L88

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
variable {R : Ranks} (P : HCParam R)

theorem P2M_GlobalTheory_JumpSets_hc_b_mono__839e30ff3836 (i i' : Fin R.m) (h : i.1 < i'.1) : P.b i < P.b i' := by sorry

alias «GlobalTheory».«JumpSets».«hc_b_mono'» := P2M_GlobalTheory_JumpSets_hc_b_mono__839e30ff3836
