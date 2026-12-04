-- Prove2me | Theorems.hex_6a.hex_62.Thm_GlobalTheory_ValConstOfPowEq_res_pullU_congr
-- name    : GlobalTheory.ValConstOfPowEq.res_pullU_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:21:48.22949+00:00
-- url     : https://prove2.me/theorems/6a62bf31-2023-57f5-84f8-5df4586e00a1
-- title:
--   Val Const Of Pow Eq: res pull U congr
-- statement:
--   The Val Const Of Pow Eq construction uses the res pull U congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L40-L43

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
variable {X Y Z : Scheme.{0}}

theorem GlobalTheory.ValConstOfPowEq.res_pullU_congr {a b : Y ⟶ X} (e : a = b) (U : X.Opens) {W : Y.Opens}
    (h : W ≤ a ⁻¹ᵁ U) (h' : W ≤ b ⁻¹ᵁ U) (x : Γ(X, U)ˣ) :
    res h (pullU a U x) = res h' (pullU b U x) := by sorry
