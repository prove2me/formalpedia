-- Prove2me | Theorems.hex_9a.hex_fb.Thm_UpperTheory_Cb_isTangentMatrix_iff_restrict_open
-- name    : UpperTheory.Cb.isTangentMatrix_iff_restrict_open
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:55:20.589463+00:00
-- url     : https://prove2.me/theorems/9afbb273-597d-56c5-ac1c-c7fdfe76cad9
-- title:
--   Cb: is Tangent Matrix iff restrict open
-- statement:
--   The Cb construction uses the is Tangent Matrix iff restrict open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/IsTangentMatrixIffRestrictOpen.lean#L288-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/IsTangentMatrixIffRestrictOpen.lean#L288-L338

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_af.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsTangentMatrixIffRestrictOpen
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
set_option autoImplicit false
noncomputable section

theorem UpperTheory.Cb.isTangentMatrix_iff_restrict_open :
    ∀ (Z Y : Scheme.{0}) (s : Z ⟶ Sp ℂ) (s' : Y ⟶ Sp ℂ) (d : ℕ) (c1 c2 : Y ⟶ Z) (h1 : c1 ≫ s = s') (h2 : c2 ≫ s = s') (V : Z.Opens) (W : Y.Opens) (c1' c2' : W.toScheme ⟶ V.toScheme) (e1 : c1' ≫ V.ι = W.ι ≫ c1) (e2 : c2' ≫ V.ι = W.ι ≫ c2) (y : CxPts s' (RingHom.id ℂ)) (y' : CxPts (W.ι ≫ s') (RingHom.id ℂ)), y'.1 ≫ W.ι = y.1 → ∀ A : Matrix (Fin d) (Fin d) ℂ, (IsTan d c1 c2 h1 h2 y A ↔ IsTan (s := V.ι ≫ s) d c1' c2' (by rw [← Category.assoc, e1, Category.assoc, h1]) (by rw [← Category.assoc, e2, Category.assoc, h2]) y' A) := by sorry
