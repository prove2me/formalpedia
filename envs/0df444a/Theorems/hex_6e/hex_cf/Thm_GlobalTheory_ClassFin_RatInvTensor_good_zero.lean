-- Prove2me | Theorems.hex_6e.hex_cf.Thm_GlobalTheory_ClassFin_RatInvTensor_good_zero
-- name    : GlobalTheory.ClassFin.RatInvTensor.good_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:34:06.003545+00:00
-- url     : https://prove2.me/theorems/6ecf2ed6-d7af-59e1-8d53-bd64445c7254
-- title:
--   Rat Inv Tensor: good zero
-- statement:
--   The Rat Inv Tensor construction uses the good zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRationalInvariantTensor.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRationalInvariantTensor.lean#L28-L29

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_bc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftTranslationReynoldsOperatorStatement
import Definitions.hex_a6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HilbertFinitenessLeftInvariantMatrixPolyStatement
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_InvariantFormEqSumInvariantTensorsStatement
import Definitions.hex_f8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemSpanRationalKroneckerInvariantsStatement
import Definitions.hex_c7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalInvariantTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.RatInvTensor
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ClassFin.RatInvTensor.good_zero (Γ : Set (Matrix ι ι ℂ)) : Good Γ 0 := by sorry
