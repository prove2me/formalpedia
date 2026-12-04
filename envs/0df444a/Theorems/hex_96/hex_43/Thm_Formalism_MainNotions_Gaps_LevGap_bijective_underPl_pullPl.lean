-- Prove2me | Theorems.hex_96.hex_43.Thm_Formalism_MainNotions_Gaps_LevGap_bijective_underPl_pullPl
-- name    : Formalism.MainNotions.Gaps.LevGap.bijective_underPl_pullPl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:01:23.23578+00:00
-- url     : https://prove2.me/theorems/96435957-190c-52b2-b636-bd7952494bcc
-- title:
--   Lev Gap: bijective under Pl pull Pl
-- statement:
--   The Lev Gap construction uses the bijective under Pl pull Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L230-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L230-L254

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
variable {E : Type} [Field E] [NumberField E] (F : Subfield E) [NumberField F]
variable {F} (c : E ≃ₐ[ℚ] E) (hF : ∀ x : E, x ∈ F ↔ c x = x) (hc : ∀ x : E, c (c x) = x)
include hF hc

theorem Formalism.MainNotions.Gaps.LevGap.bijective_underPl_pullPl [IsGalois ℚ E] (p : ℕ) (hp : p.Prime)
    (hs : {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal}.ncard = Module.finrank ℚ E)
    {ι : Type} (s : ι → (E ≃ₐ[ℚ] E)) (hinj : Function.Injective s) (h1 : ∀ i j, s j ≠ s i * c)
    (h2 : ∀ ρ, (∃ i, s i = ρ) ∨ ∃ i, s i = ρ * c)
    (w : HeightOneSpectrum (𝓞 E)) (hw : (p : 𝓞 E) ∈ w.asIdeal) :
    Function.Bijective (fun i : ι => (⟨underPl F (pullPl (s i) w),
      (natCast_mem_underPl F _ p).2 ((natCast_mem_pullPl _ w p).2 hw)⟩ :
        {v : HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal})) := by sorry
