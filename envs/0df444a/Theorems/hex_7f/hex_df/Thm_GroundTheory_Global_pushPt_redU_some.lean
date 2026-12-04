-- Prove2me | Theorems.hex_7f.hex_df.Thm_GroundTheory_Global_pushPt_redU_some
-- name    : GroundTheory.Global.pushPt_redU_some
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:51:29.455043+00:00
-- url     : https://prove2.me/theorems/7fdfc849-c8ae-5d5b-b852-8a0d79cd7c49
-- title:
--   Global: push Pt red U some
-- statement:
--   The Global construction uses the push Pt red U some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionRespectsAdd.lean#L98-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionRespectsAdd.lean#L98-L119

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

theorem GroundTheory.Global.pushPt_redU_some (V : WeierstrassCurve 𝒪) [V.IsElliptic]
    {x y : gaussRing (gaussCurve W W)}
    (h : ((V.baseChange K).baseChange (liftField K W)).toAffine.Nonsingular
      (algebraMap _ (liftField K W) x) (algebraMap _ (liftField K W) y)) :
    ∃ h' : ((V.map (residue 𝒪)).baseChange (univField (W.map (residue 𝒪)))).toAffine.Nonsingular
        (pushField W (residue _ x)) (pushField W (residue _ y)),
      pushPt W V (redU K W V (.some _ _ h)) = .some _ _ h' := by sorry
