-- Prove2me | Theorems.hex_6f.hex_8c.Thm_PositivityTheory_Xgf_UI_coeff_prod_le
-- name    : PositivityTheory.Xgf.UI.coeff_prod_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:38:40.777364+00:00
-- url     : https://prove2.me/theorems/6f8cbd0f-6dfb-5f52-856b-7ff21671d89f
-- title:
--   UI: coeff prod le
-- statement:
--   The UI construction uses the coeff prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PadicIntegralIffDenominator.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/PadicIntegralIffDenominator.lean#L15-L17

import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
import Definitions.hex_77.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementF
import Definitions.hex_25.hex_35.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PadicIntegralIffDenominator
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod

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

theorem PositivityTheory.Xgf.UI.coeff_prod_le (s : Multiset ℂ_[p]) (hs : ∀ r ∈ s, ‖r‖ ≤ 1) :
    ∀ i, ‖((s.map fun r => X - C r).prod).coeff i‖ ≤ 1 := by sorry
