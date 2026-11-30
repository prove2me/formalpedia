-- Prove2me | Theorems.hex_8a.hex_78.Thm_GlobalTheory_TestLat_SlopeModel_exists_isMetric
-- name    : GlobalTheory.TestLat.SlopeModel.exists_isMetric
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:30:27.13285+00:00
-- url     : https://prove2.me/theorems/8a7887d9-18d8-5cb3-9a03-8c5bda82ed3e
-- title:
--   Slope Model: exists is Metric
-- statement:
--   The Slope Model construction uses the exists is Metric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/IsCyclotomicExtensionFourSlopeModelField.lean#L148-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/IsCyclotomicExtensionFourSlopeModelField.lean#L148-L153

import Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_SlopeE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_11.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_IsCyclotomicExtensionFourSlopeModelField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder Kronecker MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.TestLat GlobalTheory.TestLat.SlopeModel
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n N : ℕ} {C : Type}
open NumberField
open scoped Matrix ComplexOrder
open scoped Kronecker MatrixOrder
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n N : ℕ}
  {C : Type}
omit [StarRing K]

theorem GlobalTheory.TestLat.SlopeModel.exists_isMetric (H : Matrix (Fin N) (Fin N) K)
    (hH : ∀ φ : K →+* ℂ, (H.map φ).PosDef) :
    (∃ X, _root_.GlobalTheory.TestLat.IsMetric H X) ∧ ∃ X, _root_.GlobalTheory.TestLat.IsMetric (H⁻¹)ᵀ X := by sorry
