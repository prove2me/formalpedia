-- Prove2me | Theorems.hex_55.hex_d4.Thm_PositivityTheory_ThKCT_So_level_fin
-- name    : PositivityTheory.ThKCT.So.level_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:06:50.641799+00:00
-- url     : https://prove2.me/theorems/55d4f790-57a7-5b41-a847-0173d47c8ac2
-- title:
--   So: level fin
-- statement:
--   The So construction uses the level fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinAn.lean#L160-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinAn.lean#L160-L181

import Mathlib
import Definitions.hex_74.hex_85.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_PolynomialFunctionalEvalContinuous
import Definitions.hex_96.hex_b3.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinAn
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.So
open PositivityTheory.ThKOwn.KPol
open scoped SchwartzMap LineDeriv
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (lam : V →ₗ[ℝ] V →L[ℝ] ℝ)

theorem PositivityTheory.ThKCT.So.level_fin {X Y Z S : Type} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [AddCommGroup S] [Module ℂ S]
    (pt : X → Y → Z) (hpt : ∀ z, ∃ x y, z = pt x y) (c : S →ₗ[ℂ] (X → ℂ)) (P : Submodule ℂ S) [FiniteDimensional ℂ P] {C U : Set Y}
    (hC : IsCompact C) (hU : U ∈ nhds 0) (N : Submodule ℂ (Z → ℂ)) (h1 : ∀ Ψ ∈ N, ∀ y, ∃ f ∈ P, ∀ x, Ψ (pt x y) = c f x)
    (h2 : ∀ Ψ ∈ N, ∀ x, ∀ y ∉ C, Ψ (pt x y) = 0) (h3 : ∀ Ψ ∈ N, ∀ x y, ∀ u ∈ U, Ψ (pt x (y + u)) = Ψ (pt x y)) :
    FiniteDimensional ℂ N := by sorry
