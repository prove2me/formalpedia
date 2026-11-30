-- Prove2me | Theorems.hex_d5.hex_a3.Thm_P2M_GroundTheory_Global_isGenPt_liftPt__f342869f333a
-- name    : P2M_GroundTheory_Global_isGenPt_liftPt__f342869f333a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:59:38.983532+00:00
-- url     : https://prove2.me/theorems/d5a373d7-ce2d-5fee-8c8e-2840d9919ad2
-- title:
--   P2 M Ground Theory Global is Gen Pt lift Pt  f342869f333a: P2 M Ground Theory Global is Gen Pt lift Pt  f342869f333a
-- statement:
--   The P2 M Ground Theory Global is Gen Pt lift Pt  f342869f333a construction uses the P2 M Ground Theory Global is Gen Pt lift Pt  f342869f333a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionRespectsAdd.lean#L195-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionRespectsAdd.lean#L195-L196

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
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
variable [DecidableEq (ResidueField (gaussRing (gaussCurve W W)))]
variable [W.IsElliptic]

theorem P2M_GroundTheory_Global_isGenPt_liftPt__f342869f333a : IsGenPt (W.baseChange K) (liftPt₁ K W) := by sorry

alias «GroundTheory».«Global».«isGenPt_liftPt₁» := P2M_GroundTheory_Global_isGenPt_liftPt__f342869f333a
