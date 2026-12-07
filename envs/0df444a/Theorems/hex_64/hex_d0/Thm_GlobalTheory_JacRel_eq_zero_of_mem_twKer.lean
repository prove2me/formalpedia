-- Prove2me | Theorems.hex_64.hex_d0.Thm_GlobalTheory_JacRel_eq_zero_of_mem_twKer
-- name    : GlobalTheory.JacRel.eq_zero_of_mem_twKer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:11:37.880632+00:00
-- url     : https://prove2.me/theorems/64d045ca-1163-56b4-8a04-0446924dd921
-- title:
--   Jac Rel: eq zero of mem tw Ker
-- statement:
--   The Jac Rel construction uses the eq zero of mem tw Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LanglandsLemmaUnitaryLocal.lean#L81-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LanglandsLemmaUnitaryLocal.lean#L81-L122

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_27.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalComponentConstantTermStatement
import Definitions.hex_2d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalComponentConstantTerm
import Definitions.hex_c6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicSubScalarMul
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LanglandsLemmaUnitaryLocal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.JacRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.JacRel.eq_zero_of_mem_twKer {s : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin N)
    {π : Representation ℂ (GL (Fin N) k) V} (hπ : IsSmooth π) {m : ℕ} (A : Submodule ℂ (Fin m → V))
    (hA : ∀ g, ∀ u ∈ A, (fun j => π g (u j)) ∈ A) (Λ : (Fin m → V) → ℂ)
    (hlin : ∀ u ∈ A, ∀ w ∈ A, ∀ a b : ℂ, Λ (a • u + b • w) = a * Λ u + b * Λ w)
    (hN : ∀ g ∈ unipRad k e, ∀ u ∈ A, Λ (fun j => π g (u j)) = Λ u)
    {w : Fin m → V} (hw : w ∈ A) (hw' : ∀ j, w j ∈ twKer π (unipRad k e) 1) : Λ w = 0 := by sorry
