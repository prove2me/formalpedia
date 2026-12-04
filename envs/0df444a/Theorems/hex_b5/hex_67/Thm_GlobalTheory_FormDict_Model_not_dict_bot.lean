-- Prove2me | Theorems.hex_b5.hex_67.Thm_GlobalTheory_FormDict_Model_not_dict_bot
-- name    : GlobalTheory.FormDict.Model.not_dict_bot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:14:43.666189+00:00
-- url     : https://prove2.me/theorems/b56715c2-f3b0-5588-b100-d8b3e9e6c1f5
-- title:
--   Model: not dict bot
-- statement:
--   The Model construction uses the not dict bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnitaryFinitePointsToGLFiniteAdelesIsUnitary.lean#L170-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnitaryFinitePointsToGLFiniteAdelesIsUnitary.lean#L170-L170

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitaryFinitePointsToGLFiniteAdelesIsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.ClassTransport
open scoped TensorProduct
open GlobalTheory GlobalTheory.FormDict GlobalTheory.FormDict.Model
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
local notation "F₀" => maximalRealSubfield L
variable {L n}

theorem GlobalTheory.FormDict.Model.not_dict_bot (F : FinIso L n) (π : NG.AutRep L n) : ¬ Dict F π ⊥ := by sorry
