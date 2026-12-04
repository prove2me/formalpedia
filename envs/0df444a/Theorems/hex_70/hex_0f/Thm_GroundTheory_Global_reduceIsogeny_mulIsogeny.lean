-- Prove2me | Theorems.hex_70.hex_0f.Thm_GroundTheory_Global_reduceIsogeny_mulIsogeny
-- name    : GroundTheory.Global.reduceIsogeny_mulIsogeny
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:01:53.7498+00:00
-- url     : https://prove2.me/theorems/700ff55e-acd0-5dda-942f-d75fba493547
-- title:
--   Global: reduce Isogeny mul Isogeny
-- statement:
--   The Global construction uses the reduce Isogeny mul Isogeny property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionIsogenyMap.lean#L209-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionIsogenyMap.lean#L209-L211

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

theorem GroundTheory.Global.reduceIsogeny_mulIsogeny (n : ℤ) (hn : n ≠ 0) :
    reduceIsogeny K W W (mulIsogeny (W.baseChange K) n hn) = mulIsogeny (W.map (residue 𝒪)) n hn := by sorry
