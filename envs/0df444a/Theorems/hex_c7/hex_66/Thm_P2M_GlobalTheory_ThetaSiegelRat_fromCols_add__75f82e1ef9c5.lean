-- Prove2me | Theorems.hex_c7.hex_66.Thm_P2M_GlobalTheory_ThetaSiegelRat_fromCols_add__75f82e1ef9c5
-- name    : P2M_GlobalTheory_ThetaSiegelRat_fromCols_add__75f82e1ef9c5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:29:03.744438+00:00
-- url     : https://prove2.me/theorems/c766f7e7-360b-562e-8ad1-b0982ef5d758
-- title:
--   P2 M Global Theory Theta Siegel Rat from Cols add  75f82e1ef9c5: P2 M Global Theory Theta Siegel Rat from Cols add  75f82e1ef9c5
-- statement:
--   The P2 M Global Theory Theta Siegel Rat from Cols add  75f82e1ef9c5 construction uses the P2 M Global Theory Theta Siegel Rat from Cols add  75f82e1ef9c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumDoubledWeilFixedDiagonalStabilizer.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumDoubledWeilFixedDiagonalStabilizer.lean#L50-L52

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_d4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDiagonalIntegralRationalHeisenbergStatement
import Definitions.hex_e1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicModuleNormRationalUnitEqOneStatement
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumDoubledWeilFixedDiagonalStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaSiegelRat

theorem P2M_GlobalTheory_ThetaSiegelRat_fromCols_add__75f82e1ef9c5 {R : Type} [Add R] {m n₁ n₂ : Type} (x z : Matrix m n₁ R) (y w : Matrix m n₂ R) :
    Matrix.fromCols x y + Matrix.fromCols z w = Matrix.fromCols (x + z) (y + w) := by sorry

alias «GlobalTheory».«ThetaSiegelRat».«fromCols_add'» := P2M_GlobalTheory_ThetaSiegelRat_fromCols_add__75f82e1ef9c5
