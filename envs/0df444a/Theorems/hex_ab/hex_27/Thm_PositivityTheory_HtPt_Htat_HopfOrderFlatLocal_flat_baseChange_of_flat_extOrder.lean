-- Prove2me | Theorems.hex_ab.hex_27.Thm_PositivityTheory_HtPt_Htat_HopfOrderFlatLocal_flat_baseChange_of_flat_extOrder
-- name    : PositivityTheory.HtPt.Htat.HopfOrderFlatLocal.flat_baseChange_of_flat_extOrder
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:26:26.05094+00:00
-- url     : https://prove2.me/theorems/ab2737e5-4e48-4a26-af17-7eab5c540ac2
-- title:
--   Hopf Order Flat Local: flat base Change of flat ext Order
-- statement:
--   The Hopf Order Flat Local construction uses the flat base Change of flat ext Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopfDesc.lean#L51-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopfDesc.lean#L51-L85

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4c.hex_d4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatDesc
import Definitions.hex_87.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfDesc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.HopfOrderFlatLocal

theorem PositivityTheory.HtPt.Htat.HopfOrderFlatLocal.flat_baseChange_of_flat_extOrder {R : Type} [CommRing R] {T : Type} [CommGroup T] [Finite T]
    (A : Subalgebra R (T → R)) (R' : Type) [CommRing R'] [Algebra R R'] [Module.Flat R R']
    [Module.Flat R' (extOrder (algebraMap R R') A)] : Module.Flat R' (R' ⊗[R] A) := by sorry
