-- Prove2me | Theorems.hex_7b.hex_d2.Thm_Formalism_MainNotions_Pf14_incl_inj
-- name    : Formalism.MainNotions.Pf14.incl_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:58:13.111655+00:00
-- url     : https://prove2.me/theorems/7bd23e1d-735d-5499-8889-4cf7a61fb505
-- title:
--   Pf14: incl inj
-- statement:
--   The Pf14 construction uses the incl inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ColSpanMap.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ColSpanMap.lean#L20-L25

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_6b.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ColSpanMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
variable (W Qq : Type) [CommRing W] [IsDomain W] [Field Qq] [Algebra W Qq]
variable {W Qq}

theorem Formalism.MainNotions.Pf14.incl_inj [IsFractionRing W Qq] (k : ℕ) : Function.Injective (incl W Qq k) := by sorry
