-- Prove2me | Theorems.hex_a7.hex_70.Thm_P2M_GlobalTheory_CxForm_degPart___mul_697292d3d398
-- name    : P2M_GlobalTheory_CxForm_degPart___mul_697292d3d398
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:24:34.525838+00:00
-- url     : https://prove2.me/theorems/a770e5f4-4dc4-5887-b5f2-8500c21ce3da
-- title:
--   P2 M Global Theory Cx Form deg Part   mul 697292d3d398: P2 M Global Theory Cx Form deg Part   mul 697292d3d398
-- statement:
--   The P2 M Global Theory Cx Form deg Part   mul 697292d3d398 construction uses the P2 M Global Theory Cx Form deg Part   mul 697292d3d398 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/DifferentiableAtDirD.lean#L148-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/DifferentiableAtDirD.lean#L148-L160

import Mathlib
import Definitions.hex_39.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLeibnizOfCommute
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormOneAddMulSmul
import Definitions.hex_cb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcFormLocFormChernFormula
import Definitions.hex_5d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarAdditiveComplexLinearOne
import Definitions.hex_93.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelDbarSmooth
import Definitions.hex_3d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormPullbackHolomorphic
import Definitions.hex_7f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarCommPullbackOfSmoothDelDbar
import Definitions.hex_ee.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesFormType
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BasSingleMulSelf
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_b6.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CupPair
import Definitions.hex_eb.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DifferentiableAtDirD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.GoodMetric (coordVec)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.CxForm
variable {n m : ℕ}

theorem P2M_GlobalTheory_CxForm_degPart___mul_697292d3d398 (u : Fin n ⊕ Fin n → ℂ) (k : ℕ) (α : Alt n) :
    degPart n (k + 1) (ExteriorAlgebra.ι ℂ u * α) = ExteriorAlgebra.ι ℂ u * degPart n k α ∧
      degPart n 0 (ExteriorAlgebra.ι ℂ u * α) = 0 := by sorry

alias «GlobalTheory».«CxForm».«degPart_ι_mul» := P2M_GlobalTheory_CxForm_degPart___mul_697292d3d398
