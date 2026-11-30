-- Prove2me | Theorems.hex_58.hex_78.Thm_GlobalTheory_HTGroupLocInj_starT_iotaZ
-- name    : GlobalTheory.HTGroupLocInj.starT_iotaZ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:47:46.986414+00:00
-- url     : https://prove2.me/theorems/587848b0-633e-5d88-9c12-bdb7500fd586
-- title:
--   HTGroup Loc Inj: star T iota Z
-- statement:
--   The HTGroup Loc Inj construction uses the star T iota Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMapInjectivity.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMapInjectivity.lean#L26-L32

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_33.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSigmaLiftW
import Definitions.hex_cf.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicTensorNumberFieldIsReduced
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMapInjectivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LKMid GlobalTheory.LKTrip GlobalTheory.LKRes
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTGroupLocInj
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)

theorem GlobalTheory.HTGroupLocInj.starT_iotaZ (z : ℚ_[p] ⊗[ℚ] G.F) :
    (starT G.star ℚ_[p] (iotaZ G z)).unop = iotaZ G (conjT G.F ℚ_[p] z) := by sorry
