-- Prove2me | Theorems.hex_c1.hex_9a.Thm_GlobalTheory_AdelTranslate_congAtA_glue
-- name    : GlobalTheory.AdelTranslate.congAtA_glue
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:46:26.953354+00:00
-- url     : https://prove2.me/theorems/c19a0564-6f05-550c-9847-c1221b93ba29
-- title:
--   Adel Translate: cong At A glue
-- statement:
--   The Adel Translate construction uses the cong At A glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsAdelicUnitaryTranslateStandardLattice.lean#L195-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsAdelicUnitaryTranslateStandardLattice.lean#L195-L230

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_f9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUnitaryOfSelfDual
import Definitions.hex_a7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdelicUnitaryTranslateStandardLattice
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdelTranslate
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.AdelTranslate.congAtA_glue (L : Submodule (𝓞 E) (Fin n → E)) {k k' M : ℕ} (hk : k'.Coprime k) (hM : k.Coprime M)
    {γ : Matrix (Fin n) (Fin n) E} (h : ∀ x ∈ L, (k * k') • γ *ᵥ x ∈ L) (D : ℕ) (hD : 0 < D) :
    CongAtA F L M D (glue (idem F k) γ) := by sorry
