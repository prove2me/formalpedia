-- Prove2me | Theorems.hex_8b.hex_9f.Thm_Formalism_MainNotions_Proposition5Numerics_restMemb
-- name    : Formalism.MainNotions.Proposition5Numerics.restMemb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:36:03.142397+00:00
-- url     : https://prove2.me/theorems/8b9fe1af-df64-520d-aa9a-9de95a496719
-- title:
--   Proposition5 Numerics: rest Memb
-- statement:
--   The Proposition5 Numerics construction uses the rest Memb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembFinal.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembFinal.lean#L10-L11

import Definitions.hex_86.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembershipOfThreeParts
import Definitions.hex_2e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembVB
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_17.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembXXb
import Definitions.hex_c8.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics

theorem Formalism.MainNotions.Proposition5Numerics.restMemb (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : RestMemb D CLa Ck Crk Cdeg := by sorry
