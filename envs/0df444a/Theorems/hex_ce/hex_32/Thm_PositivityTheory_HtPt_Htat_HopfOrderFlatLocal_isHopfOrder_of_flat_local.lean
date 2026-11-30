-- Prove2me | Theorems.hex_ce.hex_32.Thm_PositivityTheory_HtPt_Htat_HopfOrderFlatLocal_isHopfOrder_of_flat_local
-- name    : PositivityTheory.HtPt.Htat.HopfOrderFlatLocal.isHopfOrder_of_flat_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:26:46.392538+00:00
-- url     : https://prove2.me/theorems/ce321875-9a71-4d26-8353-d5fb59ad73a3
-- title:
--   Hopf Order Flat Local: is Hopf Order of flat local
-- statement:
--   The Hopf Order Flat Local construction uses the is Hopf Order of flat local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopfDesc.lean#L128-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopfDesc.lean#L128-L158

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

theorem PositivityTheory.HtPt.Htat.HopfOrderFlatLocal.isHopfOrder_of_flat_local :
    ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] [IsNoetherianRing R]
      (A : Subalgebra R (T → R)), (∃ d : R, d ≠ 0 ∧ ∀ f : T → R, d • f ∈ A) →
      (∀ P : Ideal R, P.IsMaximal → ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R')
        (_ : IsLocalRing R') (_ : Algebra R R'), Module.Flat R R' ∧
        (IsLocalRing.maximalIdeal R').comap (algebraMap R R') = P ∧
        IsHopfOrder (extOrder (algebraMap R R') A)) → IsHopfOrder A := by sorry
