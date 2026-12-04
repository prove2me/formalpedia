-- Prove2me | Theorems.hex_4a.hex_5e.Thm_Formalism_MainNotions_Gaps_LevGap_exists_pullPl_eq
-- name    : Formalism.MainNotions.Gaps.LevGap.exists_pullPl_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:52:30.756537+00:00
-- url     : https://prove2.me/theorems/4a5ea32d-57cf-5d96-82ac-a47d82c95703
-- title:
--   Lev Gap: exists pull Pl eq
-- statement:
--   The Lev Gap construction uses the exists pull Pl eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L117-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L117-L129

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.MainNotions.Gaps.LevGap.exists_pullPl_eq [IsGalois ℚ E] (p : ℕ) (hp : p.Prime) (w w' : HeightOneSpectrum (𝓞 E))
    (hw : (p : 𝓞 E) ∈ w.asIdeal) (hw' : (p : 𝓞 E) ∈ w'.asIdeal) :
    ∃ σ : E ≃ₐ[ℚ] E, pullPl σ w = w' := by sorry
