-- Prove2me | Theorems.hex_94.hex_8d.Thm_GlobalTheory_coef_span_finset
-- name    : GlobalTheory.coef_span_finset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:11:49.034732+00:00
-- url     : https://prove2.me/theorems/948d6359-14dc-53b7-b7a6-63aba7eee354
-- title:
--   Global Theory: coef span finset
-- statement:
--   The Global Theory construction uses the coef span finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefSpanFinset.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefSpanFinset.lean#L8-L21

import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_b8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefSpanFinset
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.coef_span_finset {l : ℕ} [Fact l.Prime] (c : Coef l) :
    ∃ s : Finset (PadicAlgCl l), (∀ x ∈ s, IsIntegral ℤ_[l] x) ∧
      ∀ x ∈ c.O, x ∈ Submodule.span ℤ_[l] (s : Set (PadicAlgCl l)) := by sorry
