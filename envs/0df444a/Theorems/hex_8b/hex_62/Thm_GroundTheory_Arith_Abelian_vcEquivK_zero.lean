-- Prove2me | Theorems.hex_8b.hex_62.Thm_GroundTheory_Arith_Abelian_vcEquivK_zero
-- name    : GroundTheory.Arith.Abelian.vcEquivK_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:18:03.70034+00:00
-- url     : https://prove2.me/theorems/8b62a27d-7c98-50c9-b233-35d5b79f209e
-- title:
--   Abelian: vc Equiv K zero
-- statement:
--   The Abelian construction uses the vc Equiv K zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeron.lean#L263-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeron.lean#L263-L263

import Mathlib
import Definitions.hex_af.hex_ad.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupReduction
import Definitions.hex_66.hex_07.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SlopeVcCountableNeighbourhoods
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  (C : VariableChange 𝒪)
variable [DecidableEq K]

theorem GroundTheory.Arith.Abelian.vcEquivK_zero : vcEquivK K W C 0 = 0 := by sorry
