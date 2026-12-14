-- Prove2me | Theorems.hex_51.hex_f4.Thm_GlobalTheory_T_valuationSubring_fractions_of_essFiniteType_complex
-- name    : GlobalTheory.T.valuationSubring_fractions_of_essFiniteType_complex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:07:45.204874+00:00
-- url     : https://prove2.me/theorems/51f49a96-5b8a-5991-a35f-e8a0e4e2c68a
-- title:
--   T: valuation Subring fractions of ess Finite Type complex
-- statement:
--   The T construction uses the valuation Subring fractions of ess Finite Type complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationSubringFractionsOfEssFiniteTypeComplexStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationSubringFractionsOfEssFiniteTypeComplexStatement.lean#L12-L13

import Mathlib
import Definitions.hex_06.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationSubringFractionsOfEssFiniteTypeComplex
import Mathlib
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_44.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationSubringFractionsOfEssFiniteTypeComplexStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valuationSubring_fractions_of_essFiniteType_complex : ∀ (L : Type) [Field L] (ψ : ℂ →+* L) (V : ValuationSubring L) (hψ : ∀ a, ψ a ∈ V), (ψ.codRestrict V hψ).EssFiniteType → ∃ s₀ : Finset L, (∀ x ∈ s₀, x ∈ V) ∧ ∀ s ∈ V, ∃ b ∈ Subring.closure (Set.range ψ ∪ ↑s₀), ∃ d ∈ Subring.closure (Set.range ψ ∪ ↑s₀), d ≠ 0 ∧ d⁻¹ ∈ V ∧ s = b / d := by sorry
