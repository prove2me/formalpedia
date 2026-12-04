-- Prove2me | Theorems.hex_d9.hex_97.Thm_GlobalTheory_FunObj_LocTest_hasTypes_twist
-- name    : GlobalTheory.FunObj.LocTest.hasTypes_twist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:19:47.699258+00:00
-- url     : https://prove2.me/theorems/d997e4bc-6b58-5ce2-97a2-b22b572a0000
-- title:
--   Loc Test: has Types twist
-- statement:
--   The Loc Test construction uses the has Types twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MoveArgsOneTranspose.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MoveArgsOneTranspose.lean#L33-L39

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_e8.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MoveArgsOneTranspose
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.LocTest
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}

theorem GlobalTheory.FunObj.LocTest.hasTypes_twist (G : GridData L sc) (t : T) (w : Pl D.host.E) (h1 : w ∉ L.Pg) (h2 : w ∈ L.Q t) (j : ℕ)
    (hξ : IsTame ((L.xiH t).loc w)⁻¹) (hμ : IsUnram ((muBase L (j + 1)).loc w)⁻¹) :
    HasTypes ((locGrid G t w).mu (j + 1))⁻¹ (parahoric _ _ _ hξ).toLevel (parahoric _ _ _ hξ).toLevel (stepFn L t w j) := by sorry
