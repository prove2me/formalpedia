-- Prove2me | Theorems.hex_ca.hex_77.Thm_Formalism_MainNotions_Gaps_LevGap_finrank_hostE_eq
-- name    : Formalism.MainNotions.Gaps.LevGap.finrank_hostE_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:41:08.909275+00:00
-- url     : https://prove2.me/theorems/ca77ce20-8815-5a91-8284-1a2fe127073e
-- title:
--   Lev Gap: finrank host E eq
-- statement:
--   The Lev Gap construction uses the finrank host E eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L338-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L338-L340

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
open Formalism.MainNotions.Gaps.LG

theorem Formalism.MainNotions.Gaps.LevGap.finrank_hostE_eq {R : Ranks} (H : Host R) : Module.finrank ℚ H.E = 2 * R.f := by sorry
