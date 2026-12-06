-- Prove2me | Theorems.hex_b7.hex_12.Thm_PositivityTheory_Xgf_differentIdeal_eq_top_of_unramified
-- name    : PositivityTheory.Xgf.differentIdeal_eq_top_of_unramified
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:38:24.827033+00:00
-- url     : https://prove2.me/theorems/b71224d9-851c-59ba-acc1-eeca0f999a9c
-- title:
--   Xgf: different Ideal eq top of unramified
-- statement:
--   The Xgf construction uses the different Ideal eq top of unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DifferentIdealEqTopOfUnramified.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DifferentIdealEqTopOfUnramified.lean#L10-L21

import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
import Definitions.hex_42.hex_41.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DifferentIdealEqTopOfUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf

theorem PositivityTheory.Xgf.differentIdeal_eq_top_of_unramified (E : Type) [Field E] [NumberField E] [IsCMField E]
    [h : Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)] :
    differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤ := by sorry
