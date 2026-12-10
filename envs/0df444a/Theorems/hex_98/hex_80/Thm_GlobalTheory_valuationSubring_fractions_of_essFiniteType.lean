-- Prove2me | Theorems.hex_98.hex_80.Thm_GlobalTheory_valuationSubring_fractions_of_essFiniteType
-- name    : GlobalTheory.valuationSubring_fractions_of_essFiniteType
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:58:18.939352+00:00
-- url     : https://prove2.me/theorems/98804e94-6bc4-5c4f-b985-7eb74e0dda91
-- title:
--   Global Theory: valuation Subring fractions of ess Finite Type
-- statement:
--   The Global Theory construction uses the valuation Subring fractions of ess Finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationSubringFractionsOfEssFiniteTypeComplex.lean#L11-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationSubringFractionsOfEssFiniteTypeComplex.lean#L11-L59

import Mathlib
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_06.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationSubringFractionsOfEssFiniteTypeComplex
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open Polynomial
open GlobalTheory

theorem GlobalTheory.valuationSubring_fractions_of_essFiniteType : ∀ (L : Type) [Field L] (ψ : ℂ →+* L) (V : ValuationSubring L) (hψ : ∀ a, ψ a ∈ V), (ψ.codRestrict V hψ).EssFiniteType → ∃ s₀ : Finset L, (∀ x ∈ s₀, x ∈ V) ∧ ∀ s ∈ V, ∃ b ∈ Subring.closure (Set.range ψ ∪ ↑s₀), ∃ d ∈ Subring.closure (Set.range ψ ∪ ↑s₀), d ≠ 0 ∧ d⁻¹ ∈ V ∧ s = b / d := by sorry
