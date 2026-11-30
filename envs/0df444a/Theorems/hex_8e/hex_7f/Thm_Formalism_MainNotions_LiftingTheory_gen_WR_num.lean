-- Prove2me | Theorems.hex_8e.hex_7f.Thm_Formalism_MainNotions_LiftingTheory_gen_WR_num
-- name    : Formalism.MainNotions.LiftingTheory.gen_WR_num
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:01:44.986132+00:00
-- url     : https://prove2.me/theorems/8e7f7a09-f6a2-5c76-aace-4b60baa311e6
-- title:
--   Lifting Theory: gen WR num
-- statement:
--   The Lifting Theory construction uses the gen WR num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L2757-L2767
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L2757-L2767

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

theorem Formalism.MainNotions.LiftingTheory.gen_WR_num (l s H r : ℕ) (hl : 3 ≤ l) (hs : s ≤ H)
    (hr : (r : ℝ) ≤ (s : ℝ) * l / ((l : ℝ) - 1) ^ 2 + cH l H) :
    ((⌈(s : ℝ) / ((l : ℝ) - 1)⌉₊ : ℕ) : ℝ) ≤ (H : ℝ) / ((l : ℝ) - 1) + 1 ∧
    ((⌈(s : ℝ) / ((l : ℝ) - 1)⌉₊ + r : ℕ) : ℝ) ≤
      (H : ℝ) * (2 * l - 1) / ((l : ℝ) - 1) ^ 2 + cH l H + 1 ∧
    (l = 5 → ((⌈(s : ℝ) / ((l : ℝ) - 1)⌉₊ + r : ℕ) : ℝ) ≤ 0.57 * (H : ℝ) + cH l H + 1) ∧
    (l = 7 → ((⌈(s : ℝ) / ((l : ℝ) - 1)⌉₊ + r : ℕ) : ℝ) ≤ 0.37 * (H : ℝ) + cH l H + 1) ∧
    (l = 11 → ((⌈(s : ℝ) / ((l : ℝ) - 1)⌉₊ + r : ℕ) : ℝ) ≤ 0.21 * (H : ℝ) + cH l H + 1) := by sorry
