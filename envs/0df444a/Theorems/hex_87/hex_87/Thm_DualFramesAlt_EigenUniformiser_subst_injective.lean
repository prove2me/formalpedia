-- Prove2me | Theorems.hex_87.hex_87.Thm_DualFramesAlt_EigenUniformiser_subst_injective
-- name    : DualFramesAlt.EigenUniformiser.subst_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:35.831813+00:00
-- url     : https://prove2.me/theorems/8787c09d-9724-4870-8cdb-d6d26b8b7fd0
-- title:
--   Eigen Uniformiser: subst injective
-- statement:
--   The Eigen Uniformiser construction uses the subst injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L91-L96

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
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
variable {O : Type*} [CommRing O]
variable {p : PowerSeries O} (hp0 : constantCoeff p = 0) (hp1 : IsUnit (coeff 1 p))
include hp0 hp1

theorem DualFramesAlt.EigenUniformiser.subst_injective {g h : PowerSeries O}
    (e : PowerSeries.subst p g = PowerSeries.subst p h) : g = h := by sorry
