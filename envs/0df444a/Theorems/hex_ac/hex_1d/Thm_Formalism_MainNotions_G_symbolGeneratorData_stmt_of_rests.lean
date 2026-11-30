-- Prove2me | Theorems.hex_ac.hex_1d.Thm_Formalism_MainNotions_G_symbolGeneratorData_stmt_of_rests
-- name    : Formalism.MainNotions.G.symbolGeneratorData.stmt_of_rests
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:58:38.98852+00:00
-- url     : https://prove2.me/theorems/ac1daa9c-62ee-50d2-92e7-5b18f8ebfc3e
-- title:
--   symbol Generator Data: stmt of rests
-- statement:
--   The symbol Generator Data construction uses the stmt of rests property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/Lemma4OfRemainingStatements.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/Lemma4OfRemainingStatements.lean#L102-L109

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_53.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_Lemma4OfRemainingStatements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem Formalism.MainNotions.G.symbolGeneratorData.stmt_of_rests (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz : ℝ)
    (h : admitted D CLa Ck Crk Cdeg → RestModel ∧ RestDivM CLa' CD Csz ∧ GeneratorSpanInclusion ∧ GeneratorImageIsSymbol ∧ RestMon ∧ RestPh) :
    Stmt D CLa Ck Crk Cdeg CLa' CD Csz := by sorry
