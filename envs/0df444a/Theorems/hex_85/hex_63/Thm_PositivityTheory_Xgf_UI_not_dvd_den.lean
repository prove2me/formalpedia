-- Prove2me | Theorems.hex_85.hex_63.Thm_PositivityTheory_Xgf_UI_not_dvd_den
-- name    : PositivityTheory.Xgf.UI.not_dvd_den
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:38:39.568588+00:00
-- url     : https://prove2.me/theorems/8563ba98-1a43-54bd-a0aa-b7e08a91ce8e
-- title:
--   UI: not dvd den
-- statement:
--   The UI construction uses the not dvd den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PadicIntegralIffDenominator.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PadicIntegralIffDenominator.lean#L35-L48

import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
import Definitions.hex_77.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementF
import Definitions.hex_25.hex_35.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PadicIntegralIffDenominator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl Polynomial
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.UI
variable {p : Nat.Primes}

theorem PositivityTheory.Xgf.UI.not_dvd_den (c : ℚ) (hc : ‖algebraMap ℚ ℂ_[p] c‖ ≤ 1) : ¬ (p : ℕ) ∣ c.den := by sorry
