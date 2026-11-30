-- Prove2me | Theorems.hex_8f.hex_55.Thm_DualFramesAlt_EigenUniformiser_eigen_uniformiser_props
-- name    : DualFramesAlt.EigenUniformiser.eigen_uniformiser_props
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:29:21.396801+00:00
-- url     : https://prove2.me/theorems/8f55cdbb-3c47-5bbe-88c2-4a5a2fd7a4f7
-- title:
--   Eigen Uniformiser: eigen uniformiser props
-- statement:
--   The Eigen Uniformiser construction uses the eigen uniformiser props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L153-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L153-L162

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]

theorem DualFramesAlt.EigenUniformiser.eigen_uniformiser_props (D : Data O Δ) (hs : IsUnit (Fintype.card Δ : O)) :
    pi1 D hs - X ∈ (Ideal.span {X ^ 2} : Ideal (PowerSeries O)) ∧
    (∀ δ, D.ρ δ (pi1 D hs) = (D.ω δ : O) • pi1 D hs) ∧
    (∀ f : PowerSeries O, ∃ g : PowerSeries O, f = PowerSeries.subst (pi1 D hs) g) := by sorry
