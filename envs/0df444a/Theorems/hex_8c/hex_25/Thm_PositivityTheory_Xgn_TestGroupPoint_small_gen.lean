-- Prove2me | Theorems.hex_8c.hex_25.Thm_PositivityTheory_Xgn_TestGroupPoint_small_gen
-- name    : PositivityTheory.Xgn.TestGroupPoint.small_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:02:44.273162+00:00
-- url     : https://prove2.me/theorems/8c25f05f-8457-46fe-b37d-7b8b1079bcf7
-- title:
--   Test Group Point: small gen
-- statement:
--   The Test Group Point construction uses the small gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MulMemPInt.lean#L193-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MulMemPInt.lean#L193-L277

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_b1.hex_7c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CntCoord
import Definitions.hex_76.hex_01.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaChar
import Definitions.hex_9c.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DetUpdateRowDiagonal
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR PositivityTheory.HtPt.Ra
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C] {I : Type} [Fintype I] [DecidableEq I]

theorem PositivityTheory.Xgn.TestGroupPoint.small_gen (hv : v.Integers R) (hp1 : v (p : C) < 1) (AA : HopfOrder (C := C) R (I → ZMod p))
    {cA cN : NNReal} (hA : HasLen v R (AFQuot p AA.carrier) cA) (hN : HasColen R v AA.carrier cN)
    (heq : cA ^ (Fintype.card (I → ZMod p) * (p - 1)) = cN ^ 2)
    {W : Type} [AddCommGroup W] [Module R W] {Dv : AA.carrier →ₗ[R] W}
    (hD : IsDerAt0 _ Dv) (hW : ∀ w : W, (p : R) • w = 0) {t : NNReal} (ht : t ^ (p - 1) = v (p : C)) :
    ∃ X : I → AA.carrier, (∀ j, (X j).1 ∈ afFun p AA.carrier) ∧
      (∀ g, Dv g ∈ Submodule.span R (Set.range fun j => Dv (X j))) ∧
      ∀ g : AA.carrier, (∀ y, v (g.1 y) ≤ t * v (p : C)) → Dv g = 0 := by sorry
