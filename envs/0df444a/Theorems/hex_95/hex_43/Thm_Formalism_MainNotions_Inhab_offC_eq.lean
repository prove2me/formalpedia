-- Prove2me | Theorems.hex_95.hex_43.Thm_Formalism_MainNotions_Inhab_offC_eq
-- name    : Formalism.MainNotions.Inhab.offC_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:07:50.737136+00:00
-- url     : https://prove2.me/theorems/95439b4a-c5c5-580d-805b-10af25c43101
-- title:
--   Inhab: off C eq
-- statement:
--   The Inhab construction uses the off C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L143-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L143-L156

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

theorem Formalism.MainNotions.Inhab.offC_eq {D D' : D7} (hR : D.R = D'.R)
    (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val) (hT2 : D.host.T2 = D'.host.T2)
    (hu0 : D.host.u0.val = D'.host.u0.val) (sc : Scale) (j : ℕ) (c : Bool) (t : G.HH D) (t' : G.HH D')
    (ht : t.val = t'.val) : offC D sc j (c, t) = offC D' sc j (c, t') := by sorry
