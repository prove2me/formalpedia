-- Prove2me | Theorems.hex_bd.hex_a3.Thm_Formalism_MainNotions_Gaps_LevGap_bijective_Psi
-- name    : Formalism.MainNotions.Gaps.LevGap.bijective_Psi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:50:48.06748+00:00
-- url     : https://prove2.me/theorems/bda3bdd7-bf3a-5776-8705-a3c8fa1b1e1e
-- title:
--   Lev Gap: bijective Psi
-- statement:
--   The Lev Gap construction uses the bijective Psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L352-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L352-L374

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
variable {R : Ranks} (H : Host R)

theorem Formalism.MainNotions.Gaps.LevGap.bijective_Psi (p : ℕ) (hp : p.Prime)
    (hs : {v : HeightOneSpectrum (𝓞 H.E) | (p : 𝓞 H.E) ∈ v.asIdeal}.ncard = Module.finrank ℚ H.E)
    (w : HeightOneSpectrum (𝓞 H.E)) (hw : (p : 𝓞 H.E) ∈ w.asIdeal) :
    Function.Bijective (fun τ : ↥(R.Psi) => (⟨underPl H.F (pullPl (H.sigmaOf (τ : R.GG)) w),
      (natCast_mem_underPl H.F _ p).2 ((natCast_mem_pullPl _ w p).2 hw)⟩ : PlT H p)) := by sorry
