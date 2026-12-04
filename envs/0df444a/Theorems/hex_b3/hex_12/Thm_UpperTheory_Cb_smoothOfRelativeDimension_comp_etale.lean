-- Prove2me | Theorems.hex_b3.hex_12.Thm_UpperTheory_Cb_smoothOfRelativeDimension_comp_etale
-- name    : UpperTheory.Cb.smoothOfRelativeDimension_comp_etale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:43:55.718369+00:00
-- url     : https://prove2.me/theorems/b3129c84-3c58-5320-87b4-96009cd27c07
-- title:
--   Cb: smooth Of Relative Dimension comp etale
-- statement:
--   The Cb construction uses the smooth Of Relative Dimension comp etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/SmoothOfRelativeDimensionCompEtale.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/SmoothOfRelativeDimensionCompEtale.lean#L6-L12

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_7a.hex_70.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SmoothOfRelativeDimensionCompEtale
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

theorem UpperTheory.Cb.smoothOfRelativeDimension_comp_etale :
    ∀ (Z Y : Scheme.{0}) (s : Z ⟶ Sp ℂ) (s' : Y ⟶ Sp ℂ) (c : Y ⟶ Z), c ≫ s = s' → ∀ (d : ℕ) [SmoothOfRelativeDimension d s], Etale c → SmoothOfRelativeDimension d s' := by sorry
