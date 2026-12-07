-- Prove2me | Theorems.hex_79.hex_78.Thm_GlobalTheory_ThetaSiegelRat_row_decomp
-- name    : GlobalTheory.ThetaSiegelRat.row_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:14:05.653698+00:00
-- url     : https://prove2.me/theorems/7978a98c-dbce-553a-ad1f-5ca1e5948a07
-- title:
--   Theta Siegel Rat: row decomp
-- statement:
--   The Theta Siegel Rat construction uses the row decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumDoubledWeilFixedDiagonalStabilizer.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumDoubledWeilFixedDiagonalStabilizer.lean#L88-L94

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
variable {K L : Type} [Field K] [CommRing L] {a b : ℕ}

theorem GlobalTheory.ThetaSiegelRat.row_decomp (x : Matrix (Fin a) (Fin b) K) (P Q R S : Matrix (Fin b) (Fin b) K) :
    Matrix.fromCols x (0 : Matrix (Fin a) (Fin b) K) * (Matrix.fromBlocks P Q R S)ᵀ =
      Matrix.fromCols (x * (P - R)ᵀ) (0 : Matrix (Fin a) (Fin b) K) + Matrix.fromCols (x * Rᵀ) (x * Rᵀ) := by sorry
