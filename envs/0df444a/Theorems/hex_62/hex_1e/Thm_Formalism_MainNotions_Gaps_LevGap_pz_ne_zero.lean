-- Prove2me | Theorems.hex_62.hex_1e.Thm_Formalism_MainNotions_Gaps_LevGap_pz_ne_zero
-- name    : Formalism.MainNotions.Gaps.LevGap.pz_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:41:08.693648+00:00
-- url     : https://prove2.me/theorems/621e56ff-e67e-512c-9c70-975c1a384dfb
-- title:
--   Lev Gap: pz ne zero
-- statement:
--   The Lev Gap construction uses the pz ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L199-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L199-L202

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
variable (σ : E →+* E) {i0 : n} {pz : 𝓞 E} {T : ℕ}

theorem Formalism.MainNotions.Gaps.LevGap.pz_ne_zero (hT : T ≠ 0) (hpz : (pz : E) * σ (pz : E) = (T : E)) : (pz : E) ≠ 0 := by sorry
