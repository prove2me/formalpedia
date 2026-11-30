-- Prove2me | Theorems.hex_a3.hex_1c.Thm_DualFramesAlt_EigenUniformiser_coeff_one_eigen_uniformiser
-- name    : DualFramesAlt.EigenUniformiser.coeff_one_eigen_uniformiser
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:20:19.32169+00:00
-- url     : https://prove2.me/theorems/a31ccfed-87bd-57e0-8776-d2bdfe3ef5a8
-- title:
--   Eigen Uniformiser: coeff one eigen uniformiser
-- statement:
--   The Eigen Uniformiser construction uses the coeff one eigen uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L58-L65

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

theorem DualFramesAlt.EigenUniformiser.coeff_one_eigen_uniformiser : coeff 1 (pi1 D hs) = 1 := by sorry
