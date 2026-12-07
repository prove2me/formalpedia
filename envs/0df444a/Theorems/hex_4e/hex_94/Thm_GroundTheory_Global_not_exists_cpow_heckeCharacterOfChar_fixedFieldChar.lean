-- Prove2me | Theorems.hex_4e.hex_94.Thm_GroundTheory_Global_not_exists_cpow_heckeCharacterOfChar_fixedFieldChar
-- name    : GroundTheory.Global.not_exists_cpow_heckeCharacterOfChar_fixedFieldChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:55:41.635503+00:00
-- url     : https://prove2.me/theorems/4e9434cb-73a1-5a54-8f84-c0b3d38905bb
-- title:
--   Global: not exists cpow hecke Character Of Char fixed Field Char
-- statement:
--   The Global construction uses the not exists cpow hecke Character Of Char fixed Field Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/AbelianHecke.lean#L110-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/AbelianHecke.lean#L110-L120

import Mathlib
import Definitions.hex_68.hex_66.Def_GroundTheory_GlobalFields_Artin_Brauer
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField IntermediateField Filter Topology Set Complex
open GroundTheory GroundTheory.Global
open GroundTheory.LocalField
universe u
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.not_exists_cpow_heckeCharacterOfChar_fixedFieldChar (H : Subgroup Gal(L/K)) (l : H →* ℂˣ)
    (hl : l ≠ 1) :
    ¬ ∃ τ : ℝ, ∀ x : IdeleGroup (fixedField H),
      ((heckeCharacterOfChar (fixedFieldChar H l)).toIdele x : ℂ) =
        ((IdeleGroup.ideleModule (fixedField H) x : ℝ) : ℂ) ^ ((τ : ℂ) * I) := by sorry
