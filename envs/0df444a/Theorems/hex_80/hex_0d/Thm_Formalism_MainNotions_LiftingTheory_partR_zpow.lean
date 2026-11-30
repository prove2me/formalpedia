-- Prove2me | Theorems.hex_80.hex_0d.Thm_Formalism_MainNotions_LiftingTheory_partR_zpow
-- name    : Formalism.MainNotions.LiftingTheory.partR_zpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:00:25.77963+00:00
-- url     : https://prove2.me/theorems/800d1cf2-9a1c-58d8-9798-faa6b56df580
-- title:
--   Lifting Theory: part R zpow
-- statement:
--   The Lifting Theory construction uses the part R zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L182-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L182-L190

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {H : LocHW l P}

theorem Formalism.MainNotions.LiftingTheory.partR_zpow {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL) (z : ℤ_[l]ˣ)
    (hz : algebraMap ℤ_[l] ↥(OL LL) (z : ℤ_[l]) =
      (((H.W K s LL h).χΓ (H.W K s LL h).gam : (↥(OL LL))ˣ) : ↥(OL LL))) (j : ℤ) :
    algebraMap ℤ_[l] ↥(OL LL) ((z ^ j : ℤ_[l]ˣ) : ℤ_[l]) =
      (((uγ (H.W K s LL h)) ^ j : (↥(OL LL))ˣ) : ↥(OL LL)) := by sorry
