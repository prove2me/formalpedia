-- Prove2me | Theorems.hex_4e.hex_a1.Thm_GlobalTheory_WeilDeligne_wdOf_laws
-- name    : GlobalTheory.WeilDeligne.wdOf_laws
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:50.365794+00:00
-- url     : https://prove2.me/theorems/4ea1a094-e320-5702-8f9d-079dbb44e4a0
-- title:
--   Weil Deligne: wd Of laws
-- statement:
--   The Weil Deligne construction uses the wd Of laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L458-L474
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L458-L474

import Mathlib
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
open MonodromyThm
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {r : G E Ω →* GL n (Qbar l)}
variable (h)

theorem GlobalTheory.WeilDeligne.wdOf_laws (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ι : Qbar l ≃+* ℂ) {a : ℕ}
    (r : G E Ω →* GL (Fin a) (Qbar l)) :
    (wdOf h hl ι r).lpDim = a ∧
    (Continuous (fun g => (r g : Matrix (Fin a) (Fin a) (Qbar l))) →
      (∀ t : Ine (F := E) A →* Multiplicative ℤ_[l], IsTameChar t → ∃ N, IsMonodromy t r N) ∧
      IsWDOf ι r (wdOf h hl ι r) ∧
      ((wdOf h hl ι r).unr ↔ ∀ σ ∈ Ine (F := E) A, r σ = 1) ∧
      ((wdOf h hl ι r).unr → ∀ (B : ValuationSubring Ω) (σ : G E Ω), IsPlaceOver B w →
        IsFrob B (normV w) σ →
        (r σ : Matrix (Fin a) (Fin a) (Qbar l)).charpoly.map ι.toRingHom =
          (((wdOf h hl ι r).frobEig).map fun α => X - C α).prod) ∧
      (∀ σ ∈ Ine (F := E) A, (r σ : Matrix (Fin a) (Fin a) (Qbar l)).charpoly.map ι.toRingHom =
        (wdOf h hl ι r).inePol σ) ∧
      ((wdOf h hl ι r).mono0 ↔ (r '' (Ine (F := E) A : Set (G E Ω))).Finite)) := by sorry
