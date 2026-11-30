-- Prove2me | Theorems.hex_58.hex_ec.Thm_GroundTheory_Arith_Abelian_coords_eq_of_some_eq
-- name    : GroundTheory.Arith.Abelian.coords_eq_of_some_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:24:25.940462+00:00
-- url     : https://prove2.me/theorems/58eca73a-6c5a-5796-a990-a585154b362a
-- title:
--   Abelian: coords eq of some eq
-- statement:
--   The Abelian construction uses the coords eq of some eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L275-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L275-L279

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
omit [IsFractionRing 𝒪 K]

theorem GroundTheory.Arith.Abelian.coords_eq_of_some_eq {x y x' y' : 𝒪} {h : (curveK K W).Nonsingular (ι x) (ι y)}
    {h' : (curveK K W).Nonsingular (ι x') (ι y')} [IsFractionRing 𝒪 K]
    (e : (Point.some _ _ h : (curveK K W).Point) = Point.some _ _ h') : x = x' ∧ y = y' := by sorry
