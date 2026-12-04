-- Prove2me | Theorems.hex_b8.hex_ba.Thm_GlobalTheory_T_semiLocalSpan_rightInvariant_of_trivial_infinity_finset
-- name    : GlobalTheory.T.semiLocalSpan_rightInvariant_of_trivial_infinity_finset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:13.694749+00:00
-- url     : https://prove2.me/theorems/b8ba00b5-e71b-50d0-ad8c-8f15e1cb0c81
-- title:
--   T: semi Local Span right Invariant of trivial infinity finset
-- statement:
--   The T construction uses the semi Local Span right Invariant of trivial infinity finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiLocalSpanRightInvariantOfTrivialInfinityFinsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiLocalSpanRightInvariantOfTrivialInfinityFinsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiLocalSpanRightInvariantOfTrivialInfinityFins
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_fb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiLocalSpanRightInvariantOfTrivialInfinityFinsStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semiLocalSpan_rightInvariant_of_trivial_infinity_finset : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E))) (F₀ : GA E a → ℂ) (k : GA E a), GeneralLinearGroup.map (pInf E) k = 1 → (∀ w ∈ S, GeneralLinearGroup.map ((pLoc E w).comp (pFin E)) k = 1) → (∀ g, F₀ (g * k) = F₀ g) → ∀ F ∈ GlobalTheory.JSW.MirSemi.locSpan S F₀, ∀ g, F (g * k) = F g := by sorry
