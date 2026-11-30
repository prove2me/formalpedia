-- Prove2me | Theorems.hex_95.hex_ed.Thm_PositivityTheory_Xgn_TestGroupPoint_gram_cong
-- name    : PositivityTheory.Xgn.TestGroupPoint.gram_cong
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:58:48.033738+00:00
-- url     : https://prove2.me/theorems/95edc7ed-6d3e-5ea6-92ad-05045b3f3b78
-- title:
--   Test Group Point: gram cong
-- statement:
--   The Test Group Point construction uses the gram cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/IsUnitOfVal.lean#L133-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/IsUnitOfVal.lean#L133-L215

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_2b.hex_bb.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsUnitOfVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx PositivityTheory.HtPt.Sgp
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint

theorem PositivityTheory.Xgn.TestGroupPoint.gram_cong {E : Type} [Field E] [NumberField E] {R : Type} [CommRing R] {p Rr n : ℕ} [Fact p.Prime] (hRr : 1 ≤ Rr)
    (e : (Fin n → 𝓞 E) →+ (Fin n → 𝓞 E) →+ ZMod (p ^ Rr)) (alt : ∀ x, e x x = 0) (bar : 𝓞 E ≃+* 𝓞 E)
    (hbar : ∀ a, bar (bar a) = a) (hadj : ∀ a x y, e (a • x) y = e x (bar a • y)) (Eg : Matrix (Ix E n) (Ix E n) R)
    (hE : ∀ m m', Eg m m' - ((e (dl m) (dl m')).val : R) ∈ Ideal.span {(p : R)}) {σ' : 𝓞 E →+* R}
    {s : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → R} (hd : IsDualOf σ' s) (x' : Fin n → R) (m : Ix E n) :
    ∑ m', Eg m m' * (s m'.2 * x' m'.1) + σ' (bar (RingOfIntegers.basis E m.2)) * ∑ l, x' l * ∑ k, s k *
      ((e (Pi.single l (RingOfIntegers.basis E k)) (Pi.single m.1 1)).val : R) ∈ Ideal.span {(p : R)} := by sorry
