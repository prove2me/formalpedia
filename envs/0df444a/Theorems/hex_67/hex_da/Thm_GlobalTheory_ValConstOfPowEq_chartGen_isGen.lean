-- Prove2me | Theorems.hex_67.hex_da.Thm_GlobalTheory_ValConstOfPowEq_chartGen_isGen
-- name    : GlobalTheory.ValConstOfPowEq.chartGen_isGen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:21:50.994009+00:00
-- url     : https://prove2.me/theorems/67da279d-94bd-5d87-a313-01110c6e4958
-- title:
--   Val Const Of Pow Eq: chart Gen is Gen
-- statement:
--   The Val Const Of Pow Eq construction uses the chart Gen is Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L95-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L95-L105

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
variable {X R : Type} {Z : Scheme.{0}}

theorem GlobalTheory.ValConstOfPowEq.chartGen_isGen (D : LB Z) (hD : D.IsLB) {Y : Scheme.{0}} (q : Y ⟶ Z) (j₀ : D.ι)
    (hj₀ : q ⁻¹ᵁ D.U j₀ = ⊤) : (chartGen D q j₀ hj₀).IsGen := by sorry
