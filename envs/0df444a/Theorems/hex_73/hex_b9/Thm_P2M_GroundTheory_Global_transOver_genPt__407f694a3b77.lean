-- Prove2me | Theorems.hex_73.hex_b9.Thm_P2M_GroundTheory_Global_transOver_genPt__407f694a3b77
-- name    : P2M_GroundTheory_Global_transOver_genPt__407f694a3b77
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:53:14.812666+00:00
-- url     : https://prove2.me/theorems/73b9f336-28eb-5bd2-913b-2b8b641cbaa9
-- title:
--   P2 M Ground Theory Global trans Over gen Pt  407f694a3b77: P2 M Ground Theory Global trans Over gen Pt  407f694a3b77
-- statement:
--   The P2 M Ground Theory Global trans Over gen Pt  407f694a3b77 construction uses the P2 M Ground Theory Global trans Over gen Pt  407f694a3b77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionNonconstant.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionNonconstant.lean#L63-L66

import Mathlib
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
import Definitions.hex_4a.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddGeneric
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_1d.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonconstant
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
variable [W'.IsElliptic]

theorem P2M_GroundTheory_Global_transOver_genPt__407f694a3b77 :
    TransOver (W'.baseChange K) (W.baseChange K).toAffine.FunctionField (genPt₂ K W W') := by sorry

alias «GroundTheory».«Global».«transOver_genPt₂» := P2M_GroundTheory_Global_transOver_genPt__407f694a3b77
