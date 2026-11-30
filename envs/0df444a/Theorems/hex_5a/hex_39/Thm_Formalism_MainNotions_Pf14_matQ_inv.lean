-- Prove2me | Theorems.hex_5a.hex_39.Thm_Formalism_MainNotions_Pf14_matQ_inv
-- name    : Formalism.MainNotions.Pf14.matQ_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:21:57.541037+00:00
-- url     : https://prove2.me/theorems/5a391701-3b56-5eed-8112-81a52cd1d770
-- title:
--   Pf14: mat Q inv
-- statement:
--   The Pf14 construction uses the mat Q inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L241-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L241-L247

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.Pf14.matQ_inv (φ : WF p n' ≃+* W) (g : Matrix (Fin k) (Fin k) (WF p n')) (hg : IsGLW g) :
    ((matQ (Qq := Qq) φ g)⁻¹).transpose = (Ng φ g).map (algebraMap W Qq) := by sorry
