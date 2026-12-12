-- Prove2me | Theorems.hex_91.hex_e1.Thm_Formalism_MainNotions_Wire_famGLmin_of_realPlaceSecondLayer
-- name    : Formalism.MainNotions.Wire.famGLmin_of_realPlaceSecondLayer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T22:04:49.108362+00:00
-- url     : https://prove2.me/theorems/91e1453c-ac40-591f-85ff-4189ade80c56
-- title:
--   Wire: fam GLmin of real Place Second Layer
-- statement:
--   The Wire construction uses the fam GLmin of real Place Second Layer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TuSizeOfRealPlaceSecondLayer.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TuSizeOfRealPlaceSecondLayer.lean#L14-L31

import Definitions.hex_ed.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamifiedLevelZeroHolds
import Definitions.hex_1d.hex_9f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfGappedMultiplicity
import Definitions.hex_a1.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TuSizeOfRealPlaceSecondLayer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT
variable {eps : ℝ}
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]

theorem Formalism.MainNotions.Wire.famGLmin_of_realPlaceSecondLayer (𝒞 : FamClass) (tie : Closed 𝒞 fun Fm _ => RealPlaceSecondLayerConditions Fm)
    (hU : ∀ D, MassRatioUnderVolume D) (hG : ∀ D, GenusMassVolumes.GenusMassAt D 2) :
    Wire.FamGLmin 𝒞 4 := by sorry
