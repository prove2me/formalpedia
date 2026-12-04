-- Prove2me | Theorems.hex_a5.hex_04.Thm_GroundTheory_Global_reduceIsogeny_val
-- name    : GroundTheory.Global.reduceIsogeny_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:02:04.355259+00:00
-- url     : https://prove2.me/theorems/a50483a2-a238-5225-8884-a016f29a8776
-- title:
--   Global: reduce Isogeny val
-- statement:
--   The Global construction uses the reduce Isogeny val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionIsogenyMap.lean#L199-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionIsogenyMap.lean#L199-L201

import Mathlib
import Definitions.hex_1d.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonconstant
import Definitions.hex_bb.hex_00.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogenyMap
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
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W W' : WeierstrassCurve 𝒪)
variable [W.IsElliptic] [W'.IsElliptic]

theorem GroundTheory.Global.reduceIsogeny_val (φ : Isogeny (W.baseChange K) (W'.baseChange K)) :
    (reduceIsogeny K W W' φ).1 = reduceFF K W W' φ.1 := by sorry
