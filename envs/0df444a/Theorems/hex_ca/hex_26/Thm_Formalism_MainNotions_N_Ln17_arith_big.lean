-- Prove2me | Theorems.hex_ca.hex_26.Thm_Formalism_MainNotions_N_Ln17_arith_big
-- name    : Formalism.MainNotions.N.Ln17.arith_big
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:36:24.314484+00:00
-- url     : https://prove2.me/theorems/ca26f849-8806-5b16-914c-1d62e4d3a804
-- title:
--   Ln17: arith big
-- statement:
--   The Ln17 construction uses the arith big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusStatementOfFontaine.lean#L76-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusStatementOfFontaine.lean#L76-L90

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
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)

theorem Formalism.MainNotions.N.Ln17.arith_big {C N r m e₀ e' a b' S lg η bd Sgv : ℝ} (hC : 320 ≤ C) (hN : 0 ≤ N) (hr : 0 ≤ r)
    (hm : 0 ≤ m) (he' : 0 ≤ e') (ha : 0 ≤ a) (hb' : 0 ≤ b') (hS : 0 ≤ S) (hlg : 0 ≤ lg) (hη : 0 ≤ η)
    (hbd : 0 ≤ bd) (hSg : Sgv ≤ a + b' + S + 1 + lg) (he : e₀ ≤ 160 * Sgv) :
    (N + 1) * r * e₀ + 0 * e₀ ≤ C * (N + 1) * r * (a + b' + S + 1 + lg + η * bd) + C * N * m * e' := by sorry
