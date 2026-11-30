-- Prove2me | Theorems.hex_6c.hex_4a.Thm_Formalism_MainNotions_N_Ln17_sg_le_alt
-- name    : Formalism.MainNotions.N.Ln17.sg_le_alt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:37:03.926026+00:00
-- url     : https://prove2.me/theorems/6c4a02f7-da6b-5a7f-a654-529a890fd03d
-- title:
--   Ln17: sg le alt
-- statement:
--   The Ln17 construction uses the sg le alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusStatementOfFontaine.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusStatementOfFontaine.lean#L43-L51

import Mathlib
import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_f1.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbHBNonneg
import Definitions.hex_69.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LenQuotSpanNeTopDvr
import Definitions.hex_16.hex_d2.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsLiftFLeSgOfThick
import Definitions.hex_99.hex_4a.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArcLiftingSetup
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_92.hex_e3.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusStatementOfFontaine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module

theorem Formalism.MainNotions.N.Ln17.sg_le_alt {n : ℕ} (l b w S η : ℕ) (size : ZMod n → ℕ) (bd : ℝ) (hl : 2 ≤ l) (hbd : 0 ≤ bd) :
    Sg l b w S η size ≤ (TruncatedSeriesCountingBounds.hB b w S η size : ℝ) / (l : ℝ) ^ 2 + ((w : ℝ) + η) / l + S + 1 +
      Real.logb l (2 * (TruncatedSeriesCountingBounds.hB b w S η size : ℝ)) + η * bd := by sorry
