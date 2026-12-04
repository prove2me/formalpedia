-- Prove2me | Theorems.hex_8d.hex_c2.Thm_P2M_GlobalTheory_FunObj_SymImageC_toBlocks___of_mem_symN_bc718fd31951
-- name    : P2M_GlobalTheory_FunObj_SymImageC_toBlocks___of_mem_symN_bc718fd31951
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:11:28.419086+00:00
-- url     : https://prove2.me/theorems/8dc21750-3f10-56ad-afdf-5b0c10c12056
-- title:
--   P2 M Global Theory Fun Obj Sym Image C to Blocks   of mem sym N bc718fd31951: P2 M Global Theory Fun Obj Sym Image C to Blocks   of mem sym N bc718fd31951
-- statement:
--   The P2 M Global Theory Fun Obj Sym Image C to Blocks   of mem sym N bc718fd31951 construction uses the P2 M Global Theory Fun Obj Sym Image C to Blocks   of mem sym N bc718fd31951 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymPrOpenBounded.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymPrOpenBounded.lean#L40-L45

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_16.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FlatTensorVacuum
import Definitions.hex_39.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralLinear
import Definitions.hex_1f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymPrOpenBounded
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SymImageC
variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n] {c : ℕ}

theorem P2M_GlobalTheory_FunObj_SymImageC_toBlocks___of_mem_symN_bc718fd31951 {u : GL (n ⊕ Fin c) k} (hu : u ∈ symN k n c) : u.val.toBlocks₁₁ = 1 := by sorry

alias «GlobalTheory».«FunObj».«SymImageC».«toBlocks₁₁_of_mem_symN» := P2M_GlobalTheory_FunObj_SymImageC_toBlocks___of_mem_symN_bc718fd31951
