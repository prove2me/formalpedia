-- Prove2me | Theorems.hex_75.hex_2f.Thm_Formalism_MainNotions_Inhab_val_dig_add
-- name    : Formalism.MainNotions.Inhab.val_dig_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:04:45.640732+00:00
-- url     : https://prove2.me/theorems/752f5418-6aa0-5a65-a69a-fdfa8349c29e
-- title:
--   Inhab: val dig add
-- statement:
--   The Inhab construction uses the val dig add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L123-L126

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf

theorem Formalism.MainNotions.Inhab.val_dig_add {φ φ' : Formalism.HC.Frame} (h : φ = φ') (s : ℕ) (u : φ.A) (u' : φ'.A) (hu : u.val = u'.val) :
    (φ.dig s + u).val = (φ'.dig s + u').val := by sorry
