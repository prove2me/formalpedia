-- Prove2me | Theorems.hex_6a.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GenericMultiplicityOne_finite_parInd
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GenericMultiplicityOne.finite_parInd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:51:13.97137+00:00
-- url     : https://prove2.me/theorems/6af3cc59-fa60-49da-bce0-718c8ad06630
-- title:
--   Generic Multiplicity One: finite par Ind
-- statement:
--   The Generic Multiplicity One construction uses the finite par Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GenericMultiplicityOne.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GenericMultiplicityOne.lean#L33-L35

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GenericMultiplicityOne
open Formalism.L2.DIV GlobalTheory.FinGL NumberField
variable {E : Type} [Field E] [NumberField E]
attribute [local instance] resField
attribute [local instance] finite_res

theorem GlobalTheory.IndefiniteRowSideFullHecke.GenericMultiplicityOne.finite_parInd {F : Type} [Field F] [Finite F] {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V) :
    FiniteDimensional ℂ (Representation.coindV (blockTri (κ := F) b).subtype σ) := by sorry
