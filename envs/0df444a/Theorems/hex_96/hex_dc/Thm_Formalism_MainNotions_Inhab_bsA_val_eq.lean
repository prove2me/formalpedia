-- Prove2me | Theorems.hex_96.hex_dc.Thm_Formalism_MainNotions_Inhab_bsA_val_eq
-- name    : Formalism.MainNotions.Inhab.bsA_val_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:02:48.23997+00:00
-- url     : https://prove2.me/theorems/96dcfc99-6aea-5eda-884b-13d888440233
-- title:
--   Inhab: bs A val eq
-- statement:
--   The Inhab construction uses the bs A val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L88-L91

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

theorem Formalism.MainNotions.Inhab.bsA_val_eq {φ φ' : Formalism.HC.Frame} (hφ : φ = φ') (h t : φ.A) (h' t' : φ'.A)
    (hh : h.val = h'.val) (ht : t.val = t'.val) : (bsA h t).val = (bsA h' t').val := by sorry
