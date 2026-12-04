-- Prove2me | Theorems.hex_98.hex_f1.Thm_GlobalTheory_CompanionTheory_RelKill_cone_apply
-- name    : GlobalTheory.CompanionTheory.RelKill.cone_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T12:47:13.798263+00:00
-- url     : https://prove2.me/theorems/98f10e4e-c62e-52c0-b9ca-21d2939b9290
-- title:
--   Rel Kill: cone apply
-- statement:
--   The Rel Kill construction uses the cone apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L80-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L80-L111

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
  {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R} {ι : Type} [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RelKill.cone_apply (hCK : ConeKill) (hCD : CovDesc) (P : CH.Pairing F₁ F₂ F₃) (U : ι → ObjectProperty C)
    (hU : ∀ α, Cosieve (U α)) {Q : ObjectProperty C} (hQ : Cosieve Q) (a : ℕ)
    (h1 : (covSy F₂ U hQ).One a) (h2 : (covSy F₃ U hQ).One (a + 1))
    (r : CH.Cn F₁ 2) (hr : CH.d F₁ 2 r = 0) (β : ∀ α, CH.Cn ((U α).ι ⋙ F₁) 1)
    (hβ : ∀ α, CH.d _ 1 (β α) = (CH.Mor.restrict F₁ (U α).ι).pullC 2 r)
    (lam : ∀ (α : ι) (S : Finset ι), α ∈ S →
      (((covSy F₂ U hQ).K S).H a →ₗ[R] ((covSy F₃ U hQ).K S).H (a + 1)))
    (lam_nat : ∀ α {S T : Finset ι} (h : S ⊆ T) hS x, lam α T (h hS) (((covSy F₂ U hQ).res h).mapH a x) =
      ((covSy F₃ U hQ).res h).mapH _ (lam α S hS x))
    (lam_diff : ∀ α α' S hS hS' x hx hz,
      ((covSy F₃ U hQ).K S).cls (etaS P U hQ β α S hS a x - etaS P U hQ β α' S hS' a x) hz =
        lam α S hS (((covSy F₂ U hQ).K S).cls x hx) - lam α' S hS' (((covSy F₂ U hQ).K S).cls x hx))
    (n : ℕ) (x : ((covSy F₂ U hQ).K ∅).X n) (hx : ((covSy F₂ U hQ).K ∅).d n x = 0) :
    rhoS P U hQ r ∅ n x ∈ ((covSy F₃ U hQ).K ∅).B (n + 2) := by sorry
