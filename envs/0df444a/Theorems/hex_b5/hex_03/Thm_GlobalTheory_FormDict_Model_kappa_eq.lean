-- Prove2me | Theorems.hex_b5.hex_03.Thm_GlobalTheory_FormDict_Model_kappa_eq
-- name    : GlobalTheory.FormDict.Model.kappa_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:15:02.824674+00:00
-- url     : https://prove2.me/theorems/b5034d47-614f-5d5f-a455-bef80d88b28f
-- title:
--   Model: kappa eq
-- statement:
--   The Model construction uses the kappa eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnitaryFinitePointsToGLFiniteAdelesIsUnitary.lean#L93-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnitaryFinitePointsToGLFiniteAdelesIsUnitary.lean#L93-L117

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

theorem GlobalTheory.FormDict.Model.kappa_eq (F G : FinIso L n) : F.κ = G.κ := by sorry
