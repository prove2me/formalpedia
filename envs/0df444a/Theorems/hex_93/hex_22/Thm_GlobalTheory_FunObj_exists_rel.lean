-- Prove2me | Theorems.hex_93.hex_22.Thm_GlobalTheory_FunObj_exists_rel
-- name    : GlobalTheory.FunObj.exists_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:28:17.682018+00:00
-- url     : https://prove2.me/theorems/9322d7e4-705f-57a3-8f6d-478ce4fa8bef
-- title:
--   Fun Obj: exists rel
-- statement:
--   The Fun Obj construction uses the exists rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsNotRelZero.lean#L125-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsNotRelZero.lean#L125-L133

import Mathlib
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_61.hex_d9.Thm_GlobalTheory_Mem_Th_OrthDec_exists_rel
import Theorems.hex_65.hex_d8.Thm_GlobalTheory_SecGlue_exists_rel
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_SecTwist_exists_rel
import Theorems.hex_53.hex_57.Thm_GlobalTheory_WeilTieCompare_exists_rel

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
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}

theorem GlobalTheory.FunObj.exists_rel (X M M' Y : Node) : ∃ R : Submodule ℂ (PolRoute G X M Y × PolRoute G X M' Y),
    (∀ a, ∃ b, (a, b) ∈ R) ∧ (∀ b, ∃ a, (a, b) ∈ R) ∧ R ≠ ⊤ := by sorry
