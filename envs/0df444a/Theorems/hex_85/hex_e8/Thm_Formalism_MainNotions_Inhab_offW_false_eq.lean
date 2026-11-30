-- Prove2me | Theorems.hex_85.hex_e8.Thm_Formalism_MainNotions_Inhab_offW_false_eq
-- name    : Formalism.MainNotions.Inhab.offW_false_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:04.747283+00:00
-- url     : https://prove2.me/theorems/85e82332-6168-42aa-82b3-2e1522fbfedb
-- title:
--   Inhab: off W false eq
-- statement:
--   The Inhab construction uses the off W false eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L173-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L173-L195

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

theorem Formalism.MainNotions.Inhab.offW_false_eq {D D' : D7} (L : SizeData₂ D) (L' : SizeData₂ D') (hR : D.R = D'.R)
    (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val) (hsc : L.sc = L'.sc) (j : ℕ)
    (t : G.HH D) (t' : G.HH D') (ht : t.val = t'.val)
    (hwj : 1 ≤ j → j ≤ D.R.m → wj D j (tauOf D (false, t)) - (G.bL L t : ℝ) =
      wj D' j (tauOf D' (false, t')) - (G.bL L' t' : ℝ)) :
    offW L j (false, t) = offW L' j (false, t') := by sorry
