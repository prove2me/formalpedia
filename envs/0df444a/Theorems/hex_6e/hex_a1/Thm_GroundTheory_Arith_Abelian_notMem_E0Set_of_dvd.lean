-- Prove2me | Theorems.hex_6e.hex_a1.Thm_GroundTheory_Arith_Abelian_notMem_E0Set_of_dvd
-- name    : GroundTheory.Arith.Abelian.notMem_E0Set_of_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:24:30.448136+00:00
-- url     : https://prove2.me/theorems/6ea1f160-019b-5118-8822-cb6be0013715
-- title:
--   Abelian: not Mem E0 Set of dvd
-- statement:
--   The Abelian construction uses the not Mem E0 Set of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L213-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L213-L217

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
variable {π : 𝒪} (hπ : Irreducible π)
include hπ

theorem GroundTheory.Arith.Abelian.notMem_E0Set_of_dvd (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄) {x y : 𝒪}
    (h : (curveK K W).Nonsingular (ι x) (ι y)) (hx : π ∣ x) (hy : π ∣ y) :
    Point.some _ _ h ∉ E0Set K W := by sorry
