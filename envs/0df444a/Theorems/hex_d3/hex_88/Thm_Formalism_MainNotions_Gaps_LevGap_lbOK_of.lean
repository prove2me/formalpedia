-- Prove2me | Theorems.hex_d3.hex_88.Thm_Formalism_MainNotions_Gaps_LevGap_lbOK_of
-- name    : Formalism.MainNotions.Gaps.LevGap.lbOK_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:40:56.92066+00:00
-- url     : https://prove2.me/theorems/d388e7fd-bbb2-5fdf-a8c1-81c049a0c8a3
-- title:
--   Lev Gap: lb OK of
-- statement:
--   The Lev Gap construction uses the lb OK of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L302-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L302-L316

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
variable {E : Type} [Field E] [NumberField E]
variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem Formalism.MainNotions.Gaps.LevGap.lbOK_of {k : ℕ} (hk : 0 < k) (P : Par F E k) (hJ : P.J = 1) (hT : P.T ≠ 0)
    (hpz : (P.pz : E) * P.σ (P.pz : E) = (P.T : E)) : P.LbOK (Module.finrank ℚ E) := by sorry
