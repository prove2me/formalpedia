-- Prove2me | Theorems.hex_c5.hex_dc.Thm_P2M_GlobalTheory_periodic_comp_ofComplex_of_vadd__e489c0519f88
-- name    : P2M_GlobalTheory_periodic_comp_ofComplex_of_vadd__e489c0519f88
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:42.463459+00:00
-- url     : https://prove2.me/theorems/c5dc48c3-513a-58a1-8db4-9af34a518f28
-- title:
--   P2 M Global Theory periodic comp of Complex of vadd  e489c0519f88: P2 M Global Theory periodic comp of Complex of vadd  e489c0519f88
-- statement:
--   The P2 M Global Theory periodic comp of Complex of vadd  e489c0519f88 construction uses the P2 M Global Theory periodic comp of Complex of vadd  e489c0519f88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsBoundedAtImInftyOfPeriodicPolynomialBound.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsBoundedAtImInftyOfPeriodicPolynomialBound.lean#L10-L22

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_5c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsBoundedAtImInftyOfPeriodicPolynomialBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory

theorem P2M_GlobalTheory_periodic_comp_ofComplex_of_vadd__e489c0519f88 {f : ℍ → ℂ} {M : ℝ} (hper : ∀ τ : ℍ, f (M +ᵥ τ) = f τ) :
    Function.Periodic (f ∘ ofComplex) M := by sorry

alias «GlobalTheory».«periodic_comp_ofComplex_of_vadd'» := P2M_GlobalTheory_periodic_comp_ofComplex_of_vadd__e489c0519f88
