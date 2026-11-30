-- Prove2me | Theorems.hex_62.hex_d3.Thm_DualFramesAlt_EigenUniformiser_uniformiser_pow_card_subst
-- name    : DualFramesAlt.EigenUniformiser.uniformiser_pow_card_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:19.086895+00:00
-- url     : https://prove2.me/theorems/62d3e1e6-6a46-4131-a9b2-d7cfc6af453a
-- title:
--   Eigen Uniformiser: uniformiser pow card subst
-- statement:
--   The Eigen Uniformiser construction uses the uniformiser pow card subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L90-L95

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
variable (D : Data O Δ)
variable (hs : IsUnit (Fintype.card Δ : O))

theorem DualFramesAlt.EigenUniformiser.uniformiser_pow_card_subst (g : PowerSeries O) :
    PowerSeries.subst (pi1 D hs) (PowerSeries.subst (X ^ Fintype.card Δ : PowerSeries O) g) =
      PowerSeries.subst (pi1 D hs ^ Fintype.card Δ) g := by sorry
