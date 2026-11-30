-- Prove2me | Theorems.hex_7a.hex_57.Thm_GlobalTheory_GalTw_coeffAutFixesCMConjugatesAndBase_symm
-- name    : GlobalTheory.GalTw.coeffAutFixesCMConjugatesAndBase_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:55:43.818859+00:00
-- url     : https://prove2.me/theorems/7a5718c3-3098-54c9-8a08-c84c7e804a11
-- title:
--   Gal Tw: coeff Aut Fixes CMConjugates And Base symm
-- statement:
--   The Gal Tw construction uses the coeff Aut Fixes CMConjugates And Base symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ShortSeriesValueTwistedEqConjugateValue.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ShortSeriesValueTwistedEqConjugateValue.lean#L27-L29

import Mathlib
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_b1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_XLaterHarmonicNotMemSpan
import Definitions.hex_47.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsNabTwist
import Definitions.hex_06.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortSeriesValueTwistedEqConjugateValue
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GalTw
open GlobalTheory GlobalTheory.GalTw

theorem GlobalTheory.GalTw.coeffAutFixesCMConjugatesAndBase_symm {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : Host E} {l : Level H} {c : Coeff l} {ta : c.F ≃+* c.F} (h : Fixes c ta) : Fixes c ta.symm := by sorry
