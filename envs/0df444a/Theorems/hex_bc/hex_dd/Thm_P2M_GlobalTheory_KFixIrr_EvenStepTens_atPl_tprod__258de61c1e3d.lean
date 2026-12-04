-- Prove2me | Theorems.hex_bc.hex_dd.Thm_P2M_GlobalTheory_KFixIrr_EvenStepTens_atPl_tprod__258de61c1e3d
-- name    : P2M_GlobalTheory_KFixIrr_EvenStepTens_atPl_tprod__258de61c1e3d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:12:52.885274+00:00
-- url     : https://prove2.me/theorems/bcddf976-cfac-517b-9f23-a6a06779c455
-- title:
--   P2 M Global Theory KFix Irr Even Step Tens at Pl tprod  258de61c1e3d: P2 M Global Theory KFix Irr Even Step Tens at Pl tprod  258de61c1e3d
-- statement:
--   The P2 M Global Theory KFix Irr Even Step Tens at Pl tprod  258de61c1e3d construction uses the P2 M Global Theory KFix Irr Even Step Tens at Pl tprod  258de61c1e3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L16-L24

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvectorStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.EvenStepTens
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}

theorem P2M_GlobalTheory_KFixIrr_EvenStepTens_atPl_tprod__258de61c1e3d (w : ι) (L : Module.End ℂ (Formalism.BasicNotions.TH.Pol P Q R S)) (f : ι → Formalism.BasicNotions.TH.Pol P Q R S) :
    atPl (V := fun _ : ι => Formalism.BasicNotions.TH.Pol P Q R S) w L (PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ (Function.update f w (L (f w))) := by sorry

alias «GlobalTheory».«KFixIrr».«EvenStepTens».«atPl_tprod'» := P2M_GlobalTheory_KFixIrr_EvenStepTens_atPl_tprod__258de61c1e3d
