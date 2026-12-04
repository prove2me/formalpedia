-- Prove2me | Theorems.hex_81.hex_39.Thm_UpperTheory_Cb_exists_integral_clopen_decomposition_of_smooth
-- name    : UpperTheory.Cb.exists_integral_clopen_decomposition_of_smooth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:44:12.818766+00:00
-- url     : https://prove2.me/theorems/81394b0f-972f-5799-9cc5-b0cbc801625f
-- title:
--   Cb: exists integral clopen decomposition of smooth
-- statement:
--   The Cb construction uses the exists integral clopen decomposition of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsIntegralClopenDecompositionOfSmooth.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsIntegralClopenDecompositionOfSmooth.lean#L7-L9

import Mathlib
import Definitions.hex_a5.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralClopenDecompositionOfSmooth
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_7e.hex_49.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsIntegralClopenDecompositionOfSmooth
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1

theorem UpperTheory.Cb.exists_integral_clopen_decomposition_of_smooth :
    ∀ (Z : Scheme.{0}) (s : Z ⟶ Sp ℂ) (d : ℕ) [SmoothOfRelativeDimension d s] [CompactSpace Z], ∃ (J : Type) (_ : Fintype J) (V : J → Z.Opens), (∀ i j, i ≠ j → V i ⊓ V j = ⊥) ∧ iSup V = ⊤ ∧ ∀ j, IsIntegral (V j).toScheme := by sorry
