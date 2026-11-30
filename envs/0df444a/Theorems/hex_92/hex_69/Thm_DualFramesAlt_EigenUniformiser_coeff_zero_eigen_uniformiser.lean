-- Prove2me | Theorems.hex_92.hex_69.Thm_DualFramesAlt_EigenUniformiser_coeff_zero_eigen_uniformiser
-- name    : DualFramesAlt.EigenUniformiser.coeff_zero_eigen_uniformiser
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:54.542788+00:00
-- url     : https://prove2.me/theorems/9269e948-0e2a-41fe-b4dc-5c86a335a371
-- title:
--   Eigen Uniformiser: coeff zero eigen uniformiser
-- statement:
--   The Eigen Uniformiser construction uses the coeff zero eigen uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L54-L56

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

theorem DualFramesAlt.EigenUniformiser.coeff_zero_eigen_uniformiser : coeff 0 (pi1 D hs) = 0 := by sorry
