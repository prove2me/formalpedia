-- Prove2me | Theorems.hex_79.hex_4d.Thm_GlobalTheory_InducedPBW_Injective_exists_symbol
-- name    : GlobalTheory.InducedPBW.Injective.exists_symbol
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:07:31.278391+00:00
-- url     : https://prove2.me/theorems/794dbec4-02fc-545b-b1ba-c9305a71baa1
-- title:
--   Injective: exists symbol
-- statement:
--   The Injective construction uses the exists symbol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationInjective.lean#L141-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationInjective.lean#L141-L174

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_8f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeSingleAdd
import Definitions.hex_5d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdXEqMonomial
import Definitions.hex_a0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UgMemSpanListProd
import Definitions.hex_94.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdPLinIsHomogeneous
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationEquivariant
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationInjective
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MvPolynomial TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW GlobalTheory.InducedPBW.Injective
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.InducedPBW.Injective.exists_symbol (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (h : IsKLieAct act) :
    ∃ φ : Ind act →ₗ[ℂ] (MvPolynomial (PIx p q) ℂ ⊗[ℂ] V), ∀ (l : List (Mat p q)) (v : V),
      φ ((indRel act).mkQ ((l.map (ugι p q)).prod ⊗ₜ[ℂ] v)) - (l.map pLin).prod ⊗ₜ[ℂ] v ∈
        degLt ℂ (PIx p q) V l.length := by sorry
