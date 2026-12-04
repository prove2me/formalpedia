-- Prove2me | Theorems.hex_75.hex_68.Thm_GroundTheory_Global_Artin_artinL_leftRegular
-- name    : GroundTheory.Global.Artin.artinL_leftRegular
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:43:00.867899+00:00
-- url     : https://prove2.me/theorems/7568d435-1bbb-53ec-ab75-f616e36eeb31
-- title:
--   Artin: artin L left Regular
-- statement:
--   The Artin construction uses the artin L left Regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Regular.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Regular.lean#L75-L82

import Mathlib
import Definitions.hex_4a.hex_20.Def_GroundTheory_GlobalFields_Artin_Induction
import Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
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
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.Artin.artinL_leftRegular [Fintype Gal(L/K)] {s : ℂ} (hs : 1 < s.re) :
    artinL K L (Representation.leftRegular ℂ Gal(L/K)).character s = dedekindZeta L s := by sorry
