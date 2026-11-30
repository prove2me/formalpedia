-- Prove2me | Theorems.hex_99.hex_2d.Thm_PositivityTheory_Xgf_NR_good_inv
-- name    : PositivityTheory.Xgf.NR.good_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:38:42.134749+00:00
-- url     : https://prove2.me/theorems/992d1793-c1ab-4b2f-a3f2-e31ae4d30a6a
-- title:
--   NR: good inv
-- statement:
--   The NR construction uses the good inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/RatProductFormula.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/RatProductFormula.lean#L31-L37

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9b.hex_02.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RatProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.NR

theorem PositivityTheory.Xgf.NR.good_inv {x : ℚ} (hx : Good x) : Good x⁻¹ := by sorry
