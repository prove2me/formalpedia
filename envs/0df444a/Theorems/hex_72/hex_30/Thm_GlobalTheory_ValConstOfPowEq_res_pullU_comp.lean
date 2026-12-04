-- Prove2me | Theorems.hex_72.hex_30.Thm_GlobalTheory_ValConstOfPowEq_res_pullU_comp
-- name    : GlobalTheory.ValConstOfPowEq.res_pullU_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:21:32.336088+00:00
-- url     : https://prove2.me/theorems/7230f104-c80f-5402-88df-c0748416fd58
-- title:
--   Val Const Of Pow Eq: res pull U comp
-- statement:
--   The Val Const Of Pow Eq construction uses the res pull U comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L36-L38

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

theorem GlobalTheory.ValConstOfPowEq.res_pullU_comp (g : Z ⟶ Y) (f : Y ⟶ X) (U : X.Opens) {W : Z.Opens}
    (h : W ≤ g ⁻¹ᵁ f ⁻¹ᵁ U) (x : Γ(X, U)ˣ) :
    res h (pullU g _ (pullU f U x)) = res (U := (g ≫ f) ⁻¹ᵁ U) h (pullU (g ≫ f) U x) := by sorry
