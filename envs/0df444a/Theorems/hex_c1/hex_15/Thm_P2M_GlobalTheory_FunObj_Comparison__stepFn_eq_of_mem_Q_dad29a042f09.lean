-- Prove2me | Theorems.hex_c1.hex_15.Thm_P2M_GlobalTheory_FunObj_Comparison__stepFn_eq_of_mem_Q_dad29a042f09
-- name    : P2M_GlobalTheory_FunObj_Comparison__stepFn_eq_of_mem_Q_dad29a042f09
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:31:23.775495+00:00
-- url     : https://prove2.me/theorems/c1154576-940a-581a-8547-7d3adf8eef4d
-- title:
--   P2 M Global Theory Fun Obj Comparison  step Fn eq of mem Q dad29a042f09: P2 M Global Theory Fun Obj Comparison  step Fn eq of mem Q dad29a042f09
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  step Fn eq of mem Q dad29a042f09 construction uses the P2 M Global Theory Fun Obj Comparison  step Fn eq of mem Q dad29a042f09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L559-L566
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L559-L566

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable (G : GridData L sc) (t : T) (w : Pl D.host.E)
open Classical

theorem P2M_GlobalTheory_FunObj_Comparison__stepFn_eq_of_mem_Q_dad29a042f09 {μ₀ : T} (hL : L.Is μ₀) (hw : w ∈ L.Q t) {j a b : ℕ} (ha : a = D.R.r + j * D.R.t)
    (hb : b = D.R.r + (j + 1) * D.R.t) (N : Matrix (Fin b) (Fin a) (OA D)) :
    stepFn L t w j ((N.map (cptO w)).submatrix (ixOf G t w hb) (ixOf G t w ha)) =
      if H : LowZero D.R.r (N.map (resS D.host.F w)) ∧ IsUnit (topL D.R.r (N.map (resS D.host.F w))).det then
        (L.xiR t w H.2.unit : ℂ) else 0 := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«stepFn_eq_of_mem_Q» := P2M_GlobalTheory_FunObj_Comparison__stepFn_eq_of_mem_Q_dad29a042f09
