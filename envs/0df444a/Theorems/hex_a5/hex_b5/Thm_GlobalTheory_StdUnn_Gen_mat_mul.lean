-- Prove2me | Theorems.hex_a5.hex_b5.Thm_GlobalTheory_StdUnn_Gen_mat_mul
-- name    : GlobalTheory.StdUnn.Gen.mat_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:36:20.743972+00:00
-- url     : https://prove2.me/theorems/a5b54b8c-a561-5c33-830c-940c6d0cac13
-- title:
--   Gen: mat mul
-- statement:
--   The Gen construction uses the mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryUnnSubgroupEqTopOfLeviUnipotentWeyl.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryUnnSubgroupEqTopOfLeviUnipotentWeyl.lean#L17-L17

import Mathlib
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_GramMatrixAdjoint
import Definitions.hex_56.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHermIsUnitGeneric
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryUnnSubgroupEqTopOfLeviUnipotentWeyl
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.Gen
open GlobalTheory.StdUnn.Model
variable {D : D7} {n : ℕ}

theorem GlobalTheory.StdUnn.Gen.mat_mul (g h : G D n) : mat (g * h) = mat g * mat h := by sorry
