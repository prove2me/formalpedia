-- Prove2me | Theorems.hex_ae.hex_d7.Thm_PositivityTheory_HtPt_Sgp_core_pull
-- name    : PositivityTheory.HtPt.Sgp.core_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:29:26.407882+00:00
-- url     : https://prove2.me/theorems/aed7ca75-2de6-5413-9099-55619f32daa7
-- title:
--   Sgp: core pull
-- statement:
--   The Sgp construction uses the core pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ValCastSub.lean#L198-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ValCastSub.lean#L198-L312

import Mathlib
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CompMemAddFun
import Definitions.hex_32.hex_38.Def_ReciprocityTheory_DualLattices_HasLenLeOfSurj
import Definitions.hex_ac.hex_90.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValCastSub
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {R : Type} [CommRing R]
variable {C : Type} [Field C] [Algebra R C] {v : Valuation C NNReal}
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem PositivityTheory.HtPt.Sgp.core_pull {p : ℕ} [Fact p.Prime] [IsAlgClosed C] [CharZero C] (hv : v.Integers R) (hp : v (p : C) < 1)
    (hp2 : p ≠ 2) [Fintype (TestPt.NAdd E n p)] [DecidableEq (TestPt.NAdd E n p)]
    (φ : (Ix E n → ZMod p) ≃+ TestPt.NAdd E n p) (hφ : ∀ x, φ (co p x) = mkN p x)
    (AA : HopfOrder (C := C) R (TestPt.NAdd E n p)) (M : Submodule R (TestPt.NAdd E n p → C)) (hM : AA.carrier = M)
    (ht : IsTight v p M) {g : ℕ} (hcard : Fintype.card (Ix E n) = g + g)
    {m : ℕ} [NeZero m] (hm : p ∣ m) (e : (Fin n → 𝓞 E) →+ (Fin n → 𝓞 E) →+ ZMod m)
    {ζ : C} (hζ : IsPrimitiveRoot ζ p)
    (hK : ∃ Kf ∈ tens M M, ∀ x x' : Fin n → 𝓞 E, Kf (mkN p x, mkN p x') = ζ ^ (e x x').val)
    (Dv : M →ₗ[R] LieDualModP p R g) (hD : IsDerAt0 _ Dv)
    (S : Set (Fin g → R)) (hS : Submodule.span R S = ⊤)
    (hs : ∀ u ∈ S, ∃ f : M, f.1 0 = 0 ∧ Dv f = Submodule.Quotient.mk u)
    (ih : (Fin n → 𝓞 E) →+ (Fin g → R))
    (hch : ∀ (x : Fin n → 𝓞 E) (f : M), (∀ x', f.1 (mkN p x') = ζ ^ (e x x').val) →
      Dv f = Submodule.Quotient.mk (ih x))
    (Hm : Matrix (Fin g) (Ix E n) R) (Eg Ei : Matrix (Ix E n) (Ix E n) R)
    (hEt : Egᵀ = -Eg) (hEi : Ei * Eg = 1) (hiso : Hm * Ei * Hmᵀ = 0)
    (hE : ∀ a b, Eg a b - ((e (dl a) (dl b)).val : R) ∈ Ideal.span {(p : R)})
    (hH : ∀ a k, Hm k a - ih (dl a) k ∈ Ideal.span {(p : R)}) :
    ∃ c : R, v (algebraMap R C c) ^ (p - 1) = v (p : C) ∧ (∀ l, c • l ∈ afLat p (hopfPull φ AA).carrier) ∧
      (∀ k, Hm k ∈ afLat p (hopfPull φ AA).carrier) ∧
      (∀ y, y ᵥ* Eg ∈ afLat p (hopfPull φ AA).carrier → ∃ u, Hm *ᵥ y = c • u) ∧
      (∀ u : Fin g → R, ∃ (y : Ix E n → R) (u' : Fin g → R), y ᵥ* Eg ∈ afLat p (hopfPull φ AA).carrier ∧
        Hm *ᵥ y = c • u + (p : R) • u') ∧
      ∀ u : Fin g → R, ∃ x : Ix E n → C,
        (∀ l ∈ afLat p (hopfPull φ AA).carrier, v (∑ j, algebraMap R C (l j) * x j) ≤ 1) ∧
        Hm.map (algebraMap R C) *ᵥ x = fun k => algebraMap R C (u k) := by sorry
