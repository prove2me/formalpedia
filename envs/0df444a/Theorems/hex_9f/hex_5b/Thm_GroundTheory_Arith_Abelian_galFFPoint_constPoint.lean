-- Prove2me | Theorems.hex_9f.hex_5b.Thm_GroundTheory_Arith_Abelian_galFFPoint_constPoint
-- name    : GroundTheory.Arith.Abelian.galFFPoint_constPoint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:39:50.859683+00:00
-- url     : https://prove2.me/theorems/9f5b9f2d-c0c2-58ea-bc85-07fa9c56a2ff
-- title:
--   Abelian: gal FFPoint const Point
-- statement:
--   The Abelian construction uses the gal FFPoint const Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L203-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L203-L214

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
omit [W₀.IsElliptic]

theorem GroundTheory.Arith.Abelian.galFFPoint_constPoint (σ : L ≃ₐ[K] L) (R : (W₀.baseChange L).toAffine.Point) :
    galFFPoint W₀ σ (constPoint (W₀.baseChange L) R) =
      constPoint (W₀.baseChange L) (galPointsHom K L W₀ σ R) := by sorry
