-- Prove2me | Theorems.hex_76.hex_99.Thm_Formalism_MainNotions_Gaps_LevGap_dualSet_latT
-- name    : Formalism.MainNotions.Gaps.LevGap.dualSet_latT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T07:41:01.013774+00:00
-- url     : https://prove2.me/theorems/76999aa9-65ab-5667-8c23-a6bc75f5f03e
-- title:
--   Lev Gap: dual Set lat T
-- statement:
--   The Lev Gap construction uses the dual Set lat T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L221-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L221-L229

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

theorem Formalism.MainNotions.Gaps.LevGap.dualSet_latT (hz : (pz : E) ≠ 0) :
    dualSet σ 1 (latT i0 pz) = (diagLat (vecAt i0 (σ (pz : E))⁻¹) : Set (n → E)) := by sorry
