-- Prove2me | Theorems.hex_65.hex_63.Thm_Formalism_MainNotions_Inhab_mem_TT_iff_val
-- name    : Formalism.MainNotions.Inhab.mem_TT_iff_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:44:09.689971+00:00
-- url     : https://prove2.me/theorems/65639f64-bf7c-537e-9c9d-1a6b661e11bb
-- title:
--   Inhab: mem TT iff val
-- statement:
--   The Inhab construction uses the mem TT iff val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L93-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L93-L106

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

theorem Formalism.MainNotions.Inhab.mem_TT_iff_val {D D' : D7} (_he : D.R.e = D'.R.e)
    (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val) (t : G.HH D) (t' : G.HH D')
    (ht : t.val = t'.val) : t ∈ D.host.TT ↔ t' ∈ D'.host.TT := by sorry
