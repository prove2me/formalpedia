-- Prove2me | Theorems.hex_6b.hex_7f.Thm_PositivityTheory_Xgn_TestGroupPoint_hdual_chart
-- name    : PositivityTheory.Xgn.TestGroupPoint.hdual_chart
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:29:33.882216+00:00
-- url     : https://prove2.me/theorems/6b7f405e-8c77-543d-8fe9-60a38e74994f
-- title:
--   Test Group Point: hdual chart
-- statement:
--   The Test Group Point construction uses the hdual chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/IsUnitOfVal.lean#L275-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/IsUnitOfVal.lean#L275-L366

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_2b.hex_bb.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsUnitOfVal
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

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
variable {E : Type} [Field E] [NumberField E] {O Ω C Li : Type} [CommRing O] [Field Ω] [Field C] [Algebra O Ω]
  [Algebra O C] [Algebra Ω C] [AddCommGroup Li] [Module Ω Li] {R : Subalgebra O Ω} {RC : Subalgebra O C}
  {hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC} {cc : E ≃+* E} {p Rr n g : ℕ}
  (Dh : HT.HTChart R Ω cc p Rr n (Module.Dual Ω Li)) (ρ : 𝓞 E →+* Module.End Ω Li) (bar : 𝓞 E ≃+* 𝓞 E)
  (io : Dh.om →ₛₗ[toRC R RC hR] (Fin g → RC)) (ev : Li → ((Fin g → C) →ₗ[C] C))
  (Hm : Matrix (Fin g) (Ix E n) RC)

theorem PositivityTheory.Xgn.TestGroupPoint.hdual_chart [Fact p.Prime] (hRr : 1 ≤ Rr) (hact : ∀ a u, Dh.ρΩ a u = u ∘ₗ ρ (bar a))
    (hev : ∀ v (u : Dh.om), ev v (fun k => (io u k : C)) = algebraMap Ω C (u.1 v))
    (hH : ∀ m k, Hm k m - io ⟨Dh.h (dl m), Dh.h_mem _⟩ k ∈ Ideal.span {(p : RC)})
    (hbar : ∀ a, bar (bar a) = a) (hadj : ∀ a x y, Dh.e (a • x) y = Dh.e x (bar a • y))
    (Eg : Matrix (Ix E n) (Ix E n) RC)
    (hE : ∀ m m', Eg m m' - ((Dh.e (dl m) (dl m')).val : RC) ∈ Ideal.span {(p : RC)})
    (σ : E →+* Ω) (σ' : 𝓞 E →+* RC) (hσ : ∀ a, (σ' a : C) = algebraMap Ω C (σ a))
    (s : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → RC) (hs : ∀ k, (s k : C) = algebraMap Ω C (σ (HT.dualInt E k)))
    (hd : IsDualOf σ' s) {r : ℕ} (b : Fin r → Li) (hb : ∀ a k, ρ a (b k) = σ a • b k)
    (v : Valuation C NNReal) (hv : ∀ c, c ∈ RC ↔ v c ≤ 1) (w : C) (hw0 : w ≠ 0) (hw1 : v w ≤ 1)
    (hpw : v (p : C) ≤ v w * v w) (a : Fin r → Ω) (x : Fin n → Ω) (hx : ∀ l, x l ∈ R) {M : ℕ} (hM : 1 ≤ M)
    (hseq : ∀ j, ∃ z ∈ R, ∑ l, x l * Dh.gram σ 1 l j = Dh.h (Pi.single j 1) (∑ k, a k • b k) + (p : Ω) ^ M * z)
    (ha : ∀ u : Fin g → RC, ∑ k, (w * algebraMap Ω C (a k)) * ev (b k) (fun j => (u j : C)) ∈ RC) (m : Ix E n) :
    v (∑ m', (Eg m m' : C) * ((Jm n s).map (algebraMap RC C) *ᵥ fun l => algebraMap Ω C (x l)) m' +
      ∑ k, algebraMap Ω C (a k) * ev (b k) fun j => (Hm j m : C)) ≤ v w := by sorry
