-- Prove2me | Theorems.hex_cc.hex_95.Thm_GlobalTheory_St_G_Unimod_exists_orthonormal
-- name    : GlobalTheory.St.G.Unimod.exists_orthonormal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:10:24.889813+00:00
-- url     : https://prove2.me/theorems/cc95667d-461b-59a2-87c0-099296d68022
-- title:
--   Unimod: exists orthonormal
-- statement:
--   The Unimod construction uses the exists orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLocalUnitaryOfSelfDualAtPlace.lean#L42-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLocalUnitaryOfSelfDualAtPlace.lean#L42-L103

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_da.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalUnitaryOfSelfDualAtPlace
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Unimod
variable {A : Type} [CommRing A] {n : ℕ} (c : A →+* A)

theorem GlobalTheory.St.G.Unimod.exists_orthonormal (hc : ∀ x, c (c x) = x) (O : Subring A) (hO : ∀ x ∈ O, c x ∈ O)
    (hnf : ∀ G : Matrix (Fin n) (Fin n) O, (∀ a b, c.restrict O O hO (G a b) = G b a) → IsUnit G.det →
      ∃ P : Matrix (Fin n) (Fin n) O, IsUnit P.det ∧ G = Pᵀ * P.map (c.restrict O O hO))
    {J : Matrix (Fin n) (Fin n) A} (hJ : IsHerm c J) (hd : IsUnit J.det)
    (Λ : Set (Fin n → A)) (g : GL (Fin n) A) (hg : ∀ x, x ∈ Λ ↔ ∀ i, ((g⁻¹).1 *ᵥ x) i ∈ O)
    (hsd : ∀ y, y ∈ Λ ↔ ∀ z ∈ Λ, hform c J z y ∈ O) :
    ∃ k : GL (Fin n) A, cT c k.1 * J * k.1 = 1 ∧ ∀ x, x ∈ Λ ↔ ∀ i, ((k⁻¹).1 *ᵥ x) i ∈ O := by sorry
