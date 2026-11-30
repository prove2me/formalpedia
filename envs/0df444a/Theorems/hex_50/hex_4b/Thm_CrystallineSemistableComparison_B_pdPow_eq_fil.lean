-- Prove2me | Theorems.hex_50.hex_4b.Thm_CrystallineSemistableComparison_B_pdPow_eq_fil
-- name    : CrystallineSemistableComparison.B.pdPow_eq_fil
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:31.510911+00:00
-- url     : https://prove2.me/theorems/504b6e95-a5c6-5022-9f90-c6c02cfad824
-- title:
--   B: pd Pow eq fil
-- statement:
--   The B construction uses the pd Pow eq fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/SubThickRees.lean#L213-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/SubThickRees.lean#L213-L213

import Mathlib
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable {O : Type} [CommRing O]
attribute [instance] Lift.ring
attribute [instance] RootExt.ring RootExt.alg
variable {b : Base} (L : b.Fun)
variable {Λ : Type} [CommRing Λ] (c : Λ →+* b.R)

theorem CrystallineSemistableComparison.B.pdPow_eq_fil (T : Thick L) (r : ℕ) : T.pdPow r = GlobalTheory.PDA.fil T.δ r := by sorry
