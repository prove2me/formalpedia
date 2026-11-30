-- Prove2me | Theorems.hex_5f.hex_e2.Thm_GlobalTheory_ThetaNest_weilIs_one_left
-- name    : GlobalTheory.ThetaNest.weilIs_one_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:00:58.556178+00:00
-- url     : https://prove2.me/theorems/5fe2332d-b65d-5b7f-a3e9-f7e36dd8d13a
-- title:
--   Theta Nest: weil Is one left
-- statement:
--   The Theta Nest construction uses the weil Is one left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsThetaPtDown.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsThetaPtDown.lean#L25-L33

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_33.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsThetaPtDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.ThetaNest
open ThetaCoord CommPairing GlobalLift
variable {S : Scheme.{0}} {T : Over S}

theorem GlobalTheory.ThetaNest.weilIs_one_left (hG : GlobalFnsSt) (P : PolAV S) {k : ℤ} {ν : LB.Gen (negLB P.A P.L k T)} (hν : ν.IsGen)
    (θ : ThetaGrp P.A P.L k T) : WeilIs P.A P.L k 1 θ.pt 1 := by sorry
