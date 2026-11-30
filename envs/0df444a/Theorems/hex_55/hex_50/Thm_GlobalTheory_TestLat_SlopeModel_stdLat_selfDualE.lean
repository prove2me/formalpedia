-- Prove2me | Theorems.hex_55.hex_50.Thm_GlobalTheory_TestLat_SlopeModel_stdLat_selfDualE
-- name    : GlobalTheory.TestLat.SlopeModel.stdLat_selfDualE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:57:46.553109+00:00
-- url     : https://prove2.me/theorems/555086b2-dadd-55ee-9e18-1553ee8f1eb5
-- title:
--   Slope Model: std Lat self Dual E
-- statement:
--   The Slope Model construction uses the std Lat self Dual E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/IsCyclotomicExtensionFourSlopeModelField.lean#L198-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/IsCyclotomicExtensionFourSlopeModelField.lean#L198-L212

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

theorem GlobalTheory.TestLat.SlopeModel.stdLat_selfDualE {E : Type} [Field E] [NumberField E] (cE : E →+* E) (n : ℕ) :
    IsSelfDualE cE (1 : Matrix (Fin n) (Fin n) E) (stdLat E n) := by sorry
