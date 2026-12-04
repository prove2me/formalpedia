-- Prove2me | Theorems.hex_56.hex_b5.Thm_GroundTheory_Global_yOf_pointMapRing
-- name    : GroundTheory.Global.yOf_pointMapRing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:09:28.50509+00:00
-- url     : https://prove2.me/theorems/56b54a0b-a4d5-5807-bb96-47bf1844bd25
-- title:
--   Global: y Of point Map Ring
-- statement:
--   The Global construction uses the y Of point Map Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionComp.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionComp.lean#L96-L101

import Mathlib
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable {F : Type*} [Field F] [DecidableEq F]
variable {L : Type*} [Field L] [DecidableEq L]

theorem GroundTheory.Global.yOf_pointMapRing (f : F →+* L) (V : WeierstrassCurve F) (P : V.toAffine.Point) :
    yOf (V.map f) (pointMapRing f V P) = f (yOf V P) := by sorry
