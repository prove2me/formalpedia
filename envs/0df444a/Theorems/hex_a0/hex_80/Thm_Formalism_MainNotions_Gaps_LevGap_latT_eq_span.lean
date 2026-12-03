-- Prove2me | Theorems.hex_a0.hex_80.Thm_Formalism_MainNotions_Gaps_LevGap_latT_eq_span
-- name    : Formalism.MainNotions.Gaps.LevGap.latT_eq_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T07:41:22.800987+00:00
-- url     : https://prove2.me/theorems/a0808a51-b1ac-511a-ab73-dd326133be43
-- title:
--   Lev Gap: lat T eq span
-- statement:
--   The Lev Gap construction uses the lat T eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L190-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L190-L193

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
variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.Gaps.LevGap.latT_eq_span (i0 : n) (pz : 𝓞 E) :
    latT i0 pz = Submodule.span (𝓞 E)
      (Set.range fun i => (Pi.single i (vecAt i0 (pz : E) i) : n → E)) := by sorry
