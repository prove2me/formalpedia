-- Prove2me | Theorems.hex_68.hex_a3.Thm_GlobalTheory_UnitaryClasses_cT_units
-- name    : GlobalTheory.UnitaryClasses.cT_units
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:47:53.938614+00:00
-- url     : https://prove2.me/theorems/68a3031e-75f2-55c4-9e8f-647708d477f4
-- title:
--   Unitary Classes: c T units
-- statement:
--   The Unitary Classes construction uses the c T units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CTUnitsLeft.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CTUnitsLeft.lean#L27-L28

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UnitaryClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {K : Type} [Field K] (σ : K →+* K) {n : ℕ}

theorem GlobalTheory.UnitaryClasses.cT_units (k : GL (Fin n) K) : cT σ (k⁻¹).val * cT σ k.val = 1 := by sorry
