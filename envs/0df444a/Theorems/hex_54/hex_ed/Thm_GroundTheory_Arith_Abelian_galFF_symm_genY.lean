-- Prove2me | Theorems.hex_54.hex_ed.Thm_GroundTheory_Arith_Abelian_galFF_symm_genY
-- name    : GroundTheory.Arith.Abelian.galFF_symm_genY
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:43:04.502769+00:00
-- url     : https://prove2.me/theorems/54ed2af2-c953-4197-a758-3ffbd9437aee
-- title:
--   Abelian: gal FF symm gen Y
-- statement:
--   The Abelian construction uses the gal FF symm gen Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L86-L88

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

theorem GroundTheory.Arith.Abelian.galFF_symm_genY (σ : L ≃ₐ[K] L) :
    (galFF W₀ σ).symm (genY (W₀.baseChange L)) = genY (W₀.baseChange L) := by sorry
