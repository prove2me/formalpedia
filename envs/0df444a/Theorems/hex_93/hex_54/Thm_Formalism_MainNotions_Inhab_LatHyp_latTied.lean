-- Prove2me | Theorems.hex_93.hex_54.Thm_Formalism_MainNotions_Inhab_LatHyp_latTied
-- name    : Formalism.MainNotions.Inhab.LatHyp.latTied
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:09:32.706655+00:00
-- url     : https://prove2.me/theorems/93548a38-1878-5e81-8349-a344383a3670
-- title:
--   Lat Hyp: lat Tied
-- statement:
--   The Lat Hyp construction uses the lat Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesLat.lean#L121-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesLat.lean#L121-L146

import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_d8.hex_96.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesLat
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
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.MainNotions.Inhab.LatHyp
variable {D : D7} {hT : GatTies D} {L : SizeData₂ D} {X : G.Inst D L} (H : LatHyp hT X)

theorem Formalism.MainNotions.Inhab.LatHyp.latTied
    (hf : ∀ j ∈ SizeData₂.lifts D, ∀ (τ : D.what₂.Tau) (z : Bool × G.HH D),
      (D.eTau τ : D.R.GG) = G.plGG D z → G.fill X (G.bL L) j z = wj D j τ) :
    G.LatTied hT X H.latInst := by sorry
