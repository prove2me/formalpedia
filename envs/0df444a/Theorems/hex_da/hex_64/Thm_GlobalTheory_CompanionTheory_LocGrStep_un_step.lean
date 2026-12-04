-- Prove2me | Theorems.hex_da.hex_64.Thm_GlobalTheory_CompanionTheory_LocGrStep_un_step
-- name    : GlobalTheory.CompanionTheory.LocGrStep.un_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:35:15.726973+00:00
-- url     : https://prove2.me/theorems/da64d25b-653d-5cbe-afe5-f82e619a5e3c
-- title:
--   Loc Gr Step: un step
-- statement:
--   The Loc Gr Step construction uses the un step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGradedVanishing.lean#L412-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGradedVanishing.lean#L412-L438

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Definitions.hex_9b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrame
import Definitions.hex_ae.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycle
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelation
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGrStep
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {d : ℕ}
variable {Fil : ℤ → IdF Φ.A} {E : Frame Φ (d + 1)} {σ : ∀ T : C, E.D ⟶ T} {r : ℤ}
  {π : ∀ n, CH.H (gr Fil r) n →ₗ[R] CH.H (gr (Fl Fil E) r) n}
  {ε : ∀ n, CH.H (gr (Fl Fil E) (r - 1)) n →ₗ[R] CH.H (gr Fil r) (n + 1)}
  {θ : ∀ n, CH.H (gr (Fl Fil E) r) n →ₗ[R] CH.H (gr (Fl Fil E) (r - 1)) n}

theorem GlobalTheory.CompanionTheory.LocGrStep.un_step (hF : IsFil Φ Fil) (hc : E.GrConst Fil) (P : Pack Fil E σ r π ε θ)
    (h0 : ∀ j, LG (Fl Fil E) (Cut.E1 E) Cut.can r j) (h1 : ∀ j, LG (Fl Fil E) (Cut.E1 E) Cut.can (r - 1) j)
    {k q : ℕ} (hr : r = k + 1 + q) (xa : Idx (k + 1) d → Φ.A.obj E.D) (xb : Idx k d → Φ.A.obj E.D)
    (hxa : ∀ I, xa I ∈ (Fil q).S E.D) (hxb : ∀ I, xb I ∈ (Fil q).S E.D)
    (h : Rep (Fil r) (Fil (r + 1)) (fun s => ∑ I : Idx (k + 1) d, E.form σ (Fin.succ ∘ I.1) (xa I) s +
      ∑ I : Idx k d, E.form σ (Fin.cons 0 (Fin.succ ∘ I.1)) (xb I) s) 0) :
    (∀ I, xa I ∈ (Fil ((q : ℤ) + 1)).S E.D) ∧ (∀ I, xb I ∈ (Fil ((q : ℤ) + 1)).S E.D) := by sorry
