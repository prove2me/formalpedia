-- Prove2me | Theorems.hex_ac.hex_06.Thm_Formalism_MainNotions_flipOneThree_Pf_emb_inj
-- name    : Formalism.MainNotions.flipOneThree.Pf.emb_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:59:21.607132+00:00
-- url     : https://prove2.me/theorems/ac06505b-7412-5e3c-a51f-ea2f82fb4a6c
-- title:
--   Pf: emb inj
-- statement:
--   The Pf construction uses the emb inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundSmallDepth.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundSmallDepth.lean#L44-L48

import Definitions.hex_c0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MapMDetUnit
import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} (R : RS p n') {k : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.emb_inj {w w' : Fin k → R.W} (h : (emb w : Fin k → R.Qq) = emb w') : w = w' := by sorry
