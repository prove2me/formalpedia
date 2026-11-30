-- Prove2me | Theorems.hex_82.hex_bc.Thm_GroundTheory_Arith_Abelian_galFF_genY
-- name    : GroundTheory.Arith.Abelian.galFF_genY
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:23:01.297145+00:00
-- url     : https://prove2.me/theorems/82bc5def-856e-4c4f-ae4a-83efdb0934ed
-- title:
--   Abelian: gal FF gen Y
-- statement:
--   The Abelian construction uses the gal FF gen Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L64-L66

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

theorem GroundTheory.Arith.Abelian.galFF_genY (σ : L ≃ₐ[K] L) : galFF W₀ σ (genY (W₀.baseChange L)) = genY (W₀.baseChange L) := by sorry
