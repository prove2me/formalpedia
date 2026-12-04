-- Prove2me | Theorems.hex_d0.hex_dc.Thm_GlobalTheory_VacuumWeight_diagonal_eq_sum_Eab
-- name    : GlobalTheory.VacuumWeight.diagonal_eq_sum_Eab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:14:51.786181+00:00
-- url     : https://prove2.me/theorems/d0dcccc6-64a9-5cec-87f8-78169fa2c0f6
-- title:
--   Vacuum Weight: diagonal eq sum Eab
-- statement:
--   The Vacuum Weight construction uses the diagonal eq sum Eab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2DiagonalOne.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2DiagonalOne.lean#L11-L20

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_7f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAct2DiagonalOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
open GlobalTheory GlobalTheory.VacuumWeight

theorem GlobalTheory.VacuumWeight.diagonal_eq_sum_Eab {r s : ℕ} (D : Ix r s → ℂ) :
    Matrix.diagonal D = ∑ c, D c • Eab c c := by sorry
