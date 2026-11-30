-- Prove2me | Theorems.hex_49.hex_9d.Thm_Formalism_MainNotions_Inhab_offW_true_eq
-- name    : Formalism.MainNotions.Inhab.offW_true_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:15:54.532513+00:00
-- url     : https://prove2.me/theorems/499d68cc-842f-4971-aa87-70e8603064cc
-- title:
--   Inhab: off W true eq
-- statement:
--   The Inhab construction uses the off W true eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L158-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L158-L171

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

theorem Formalism.MainNotions.Inhab.offW_true_eq {D D' : D7} (L : SizeData₂ D) (L' : SizeData₂ D') (hR : D.R = D'.R)
    (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val) (hT2 : D.host.T2 = D'.host.T2)
    (hu0 : D.host.u0.val = D'.host.u0.val) (hsc : L.sc = L'.sc) (j : ℕ)
    (t : G.HH D) (t' : G.HH D') (ht : t.val = t'.val)
    (hwj : 1 ≤ j → j ≤ D.R.m → wj D j (tauOf D (true, t)) = wj D' j (tauOf D' (true, t'))) :
    offW L j (true, t) = offW L' j (true, t') := by sorry
