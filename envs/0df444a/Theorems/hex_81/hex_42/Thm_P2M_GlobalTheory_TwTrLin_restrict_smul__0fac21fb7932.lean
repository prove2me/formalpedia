-- Prove2me | Theorems.hex_81.hex_42.Thm_P2M_GlobalTheory_TwTrLin_restrict_smul__0fac21fb7932
-- name    : P2M_GlobalTheory_TwTrLin_restrict_smul__0fac21fb7932
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:53:15.207224+00:00
-- url     : https://prove2.me/theorems/81421fa6-81b2-5c72-b4f7-eb357b20faba
-- title:
--   P2 M Global Theory Tw Tr Lin restrict smul  0fac21fb7932: P2 M Global Theory Tw Tr Lin restrict smul  0fac21fb7932
-- statement:
--   The P2 M Global Theory Tw Tr Lin restrict smul  0fac21fb7932 construction uses the P2 M Global Theory Tw Tr Lin restrict smul  0fac21fb7932 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroOfIsOpen.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroOfIsOpen.lean#L121-L123

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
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
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
open GlobalTheory GlobalTheory.TwTrLin
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem P2M_GlobalTheory_TwTrLin_restrict_smul__0fac21fb7932 {W : Submodule ℂ V} (L : V →ₗ[ℂ] V) (c : ℂ) (h₁ : ∀ v ∈ W, L v ∈ W)
    (h : ∀ v ∈ W, (c • L) v ∈ W) : (c • L).restrict h = c • L.restrict h₁ := by sorry

alias «GlobalTheory».«TwTrLin».«restrict_smul'» := P2M_GlobalTheory_TwTrLin_restrict_smul__0fac21fb7932
