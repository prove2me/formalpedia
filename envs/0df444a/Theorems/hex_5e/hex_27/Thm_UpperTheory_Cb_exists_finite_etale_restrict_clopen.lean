-- Prove2me | Theorems.hex_5e.hex_27.Thm_UpperTheory_Cb_exists_finite_etale_restrict_clopen
-- name    : UpperTheory.Cb.exists_finite_etale_restrict_clopen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:43:14.846625+00:00
-- url     : https://prove2.me/theorems/5e2784db-b6f8-5e84-a1dd-a226cbe8c779
-- title:
--   Cb: exists finite etale restrict clopen
-- statement:
--   The Cb construction uses the exists finite etale restrict clopen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsFiniteEtaleRestrictClopen.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsFiniteEtaleRestrictClopen.lean#L7-L20

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_6f.hex_98.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsFiniteEtaleRestrictClopen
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

theorem UpperTheory.Cb.exists_finite_etale_restrict_clopen :
    ∀ (Y Z : Scheme.{0}) (c : Y ⟶ Z) (V : Z.Opens) (W : Y.Opens), IsClosed (W : Set Y) → W ≤ c ⁻¹ᵁ V → IsFinite c → Etale c → ∃ c' : W.toScheme ⟶ V.toScheme, c' ≫ V.ι = W.ι ≫ c ∧ IsFinite c' ∧ Etale c' := by sorry
