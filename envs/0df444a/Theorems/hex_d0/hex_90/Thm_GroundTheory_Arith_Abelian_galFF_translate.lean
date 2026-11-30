-- Prove2me | Theorems.hex_d0.hex_90.Thm_GroundTheory_Arith_Abelian_galFF_translate
-- name    : GroundTheory.Arith.Abelian.galFF_translate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:40:34.937254+00:00
-- url     : https://prove2.me/theorems/d0908e31-47b3-5771-8625-f60560cb42b4
-- title:
--   Abelian: gal FF translate
-- statement:
--   The Abelian construction uses the gal FF translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L235-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L235-L239

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_e2.hex_41.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TorsionGalois
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WithZero
open scoped Polynomial.Bivariate
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] (W₀ : WeierstrassCurve K)
variable [DecidableEq L] [W₀.IsElliptic]
variable [IsAlgClosed L]

theorem GroundTheory.Arith.Abelian.galFF_translate (σ : L ≃ₐ[K] L) (R : (W₀.baseChange L).toAffine.Point)
    (f : (W₀.baseChange L).toAffine.FunctionField) :
    galFF W₀ σ (translate (W₀.baseChange L) R f) =
      translate (W₀.baseChange L) (galPointsHom K L W₀ σ R) (galFF W₀ σ f) := by sorry
