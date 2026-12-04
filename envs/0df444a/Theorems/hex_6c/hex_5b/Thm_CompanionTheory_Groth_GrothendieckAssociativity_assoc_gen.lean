-- Prove2me | Theorems.hex_6c.hex_5b.Thm_CompanionTheory_Groth_GrothendieckAssociativity_assoc_gen
-- name    : CompanionTheory.Groth.GrothendieckAssociativity.assoc_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:05:47.347562+00:00
-- url     : https://prove2.me/theorems/6c5bdc12-ea3a-5b8e-a168-30359c462cac
-- title:
--   Grothendieck Associativity: assoc gen
-- statement:
--   The Grothendieck Associativity construction uses the assoc gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/MulClassBasisRight.lean#L42-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/MulClassBasisRight.lean#L42-L62

import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_6d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTwoBlocksEmptyProductLeftStatement
import Definitions.hex_7f.hex_29.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_MulClassBasisRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.ProdReorder
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open CompanionTheory.Groth.GrothendieckAssociativity

theorem CompanionTheory.Groth.GrothendieckAssociativity.assoc_gen (h : MulCls k) {r s t : ℕ} {V₁ V₂ V₃ U U' : Type} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup U'] [Module ℂ U']
    (π₁ : Representation ℂ (GL (Fin r) k) V₁) (π₂ : Representation ℂ (GL (Fin s) k) V₂)
    (π₃ : Representation ℂ (GL (Fin t) k) V₃) (P : Representation ℂ (GL (Fin (r + s)) k) U)
    (R : Representation ℂ (GL (Fin (s + t)) k) U') (φ : Nonempty (P.Equiv (prod₂ π₁ π₂)))
    (ψ : Nonempty (R.Equiv (prod₂ π₂ π₃))) (s₁ : IsSmooth π₁) (s₂ : IsSmooth π₂) (s₃ : IsSmooth π₃)
    (sP : IsSmooth P) (sR : IsSmooth R) (f₁ : HasFiniteLength π₁) (f₃ : HasFiniteLength π₃)
    (fP : HasFiniteLength P) (fR : HasFiniteLength R) :
    mulR (cl0 P) (cl0 π₃) = mulR (cl0 π₁) (cl0 R) := by sorry
