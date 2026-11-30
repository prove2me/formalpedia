-- Prove2me | Theorems.hex_50.hex_a7.Thm_Formalism_MainNotions_Pf14_matQ_mul
-- name    : Formalism.MainNotions.Pf14.matQ_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:35:23.771128+00:00
-- url     : https://prove2.me/theorems/50a75dd9-e797-54f7-b21b-5a2c41ac99dc
-- title:
--   Pf14: mat Q mul
-- statement:
--   The Pf14 construction uses the mat Q mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L232-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L232-L235

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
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
variable {p n' : ℕ} [Fact p.Prime] {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem Formalism.MainNotions.Pf14.matQ_mul (φ : WF p n' ≃+* W) (g g' : Matrix (Fin k) (Fin k) (WF p n')) :
    matQ (Qq := Qq) φ (g * g') = matQ φ g * matQ φ g' := by sorry
