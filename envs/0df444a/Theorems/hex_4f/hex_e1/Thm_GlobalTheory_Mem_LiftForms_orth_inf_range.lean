-- Prove2me | Theorems.hex_4f.hex_e1.Thm_GlobalTheory_Mem_LiftForms_orth_inf_range
-- name    : GlobalTheory.Mem.LiftForms.orth_inf_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:48:29.636783+00:00
-- url     : https://prove2.me/theorems/4fe17611-480b-50d3-9b88-140bf9bd02bd
-- title:
--   Lift Forms: orth inf range
-- statement:
--   The Lift Forms construction uses the orth inf range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRangeMulVec.lean#L18-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRangeMulVec.lean#L18-L61

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
variable {K V M : Type} [Field K] {σ : K →+* ℂ} [AddCommGroup V] [Module K V]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]

theorem GlobalTheory.Mem.LiftForms.orth_inf_range (Ker : Submodule ℂ M) (eM : M →ₗ[ℂ] M) (hid : eM ∘ₗ eM = eM) (hsa : eM.IsSymmetric)
    (J : V →ₛₗ[σ] M) (Zl Zg : Set V) (op : V → V) (hop : ∀ x, eM (J x) = J (op x))
    (h1 : ∀ x ∈ Zl, J x ∈ Kerᗮ) (h2 : ∀ w, (∀ x ∈ Zl, inner ℂ (J x) w = 0) → w ∈ Ker)
    (h3 : ∀ x ∈ Zl, op x ∈ Zg) (h4 : Zg ⊆ Zl) (h5 : ∀ x ∈ Zg, op x = x) :
    Kerᗮ ⊓ LinearMap.range eM = Submodule.span ℂ (J '' Zg) ∧
      ∀ y, eM (Kerᗮ.starProjection y) = (Kerᗮ ⊓ LinearMap.range eM).starProjection y := by sorry
