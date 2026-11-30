-- Prove2me | Theorems.hex_99.hex_94.Thm_Formalism_MainNotions_Pf14_psi_surj
-- name    : Formalism.MainNotions.Pf14.psi_surj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:37:33.409005+00:00
-- url     : https://prove2.me/theorems/9994d00a-acde-54e8-ba65-5e2637c72177
-- title:
--   Pf14: psi surj
-- statement:
--   The Pf14 construction uses the psi surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ColSpanMap.lean#L127-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ColSpanMap.lean#L127-L133

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_6b.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ColSpanMap
import Theorems.hex_da.hex_de.Thm_Formalism_TwoAdicCyclotomicDecomposition_ModelEmbedding_psi_surj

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
variable {W : Type} [CommRing W]

theorem Formalism.MainNotions.Pf14.psi_surj {r K : ℕ} (I : Ideal W) (A : Fin r → Fin K → W) : Function.Surjective (psi I A) := by sorry
