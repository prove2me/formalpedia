-- Prove2me | Theorems.hex_85.hex_2f.Thm_GlobalTheory_UnitaryClasses_gramOn_basis_mulVec_injective
-- name    : GlobalTheory.UnitaryClasses.gramOn_basis_mulVec_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:09:09.583316+00:00
-- url     : https://prove2.me/theorems/852fc23d-fda8-54ce-b154-b24813ce7c0d
-- title:
--   Unitary Classes: gram On basis mul Vec injective
-- statement:
--   The Unitary Classes construction uses the gram On basis mul Vec injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetHermitianTotallyPositive.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetHermitianTotallyPositive.lean#L21-L31

import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_66.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveMulVecMapBasis
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetHermitianTotallyPositive
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.UnitaryClasses

theorem GlobalTheory.UnitaryClasses.gramOn_basis_mulVec_injective {E : Type} [Field E] {n : ℕ}
    (V : Submodule E (Fin n → E)) (τ : E →+* ℂ) :
    Function.Injective (Matrix.of fun k i => τ ((Module.finBasis E V i).1 k) :
        Matrix (Fin n) (Fin (Module.finrank E V)) ℂ).mulVec := by sorry
