-- Prove2me | Theorems.hex_8e.hex_92.Thm_GlobalTheory_TestLat_SlopeModel_muDef_std
-- name    : GlobalTheory.TestLat.SlopeModel.muDef_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:11:10.534961+00:00
-- url     : https://prove2.me/theorems/8e9254e7-820e-5354-9fb7-70d89cbcdbb1
-- title:
--   Slope Model: mu Def std
-- statement:
--   The Slope Model construction uses the mu Def std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/IsCyclotomicExtensionFourSlopeModelField.lean#L290-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/IsCyclotomicExtensionFourSlopeModelField.lean#L290-L317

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

theorem GlobalTheory.TestLat.SlopeModel.muDef_std [IsTotallyComplex K] (hN : 0 < N) :
    Formalism.HN.muDef (Pi.basisFun K (Fin N)) (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ))
      (Submodule.span (𝓞 K) (Set.range (Pi.basisFun K (Fin N)))) = 0 := by sorry
