-- Prove2me | Theorems.hex_99.hex_7c.Thm_PositivityTheory_HtPt_Mj_res_hopf
-- name    : PositivityTheory.HtPt.Mj.res_hopf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:50:56.931133+00:00
-- url     : https://prove2.me/theorems/997c4f38-b5c1-5b30-9a77-4502a9c310cb
-- title:
--   Mj: res hopf
-- statement:
--   The Mj construction uses the res hopf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MjBase.lean#L142-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MjBase.lean#L142-L159

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_a3.hex_60.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MjBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mj
variable {R : Type} [CommRing R]
variable {X Y Z : Type}
variable {T H : Type} [CommGroup T] [CommGroup H]

theorem PositivityTheory.HtPt.Mj.res_hopf {ι : H →* T} (hι : Function.Injective ι) {A : Subalgebra R (T → R)} (hA : IsHopfOrder A)
    (hp : Module.Projective R (resOrder ι A)) : IsHopfOrder (resOrder ι A) := by sorry
