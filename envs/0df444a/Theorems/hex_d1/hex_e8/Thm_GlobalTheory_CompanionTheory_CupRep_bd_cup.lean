-- Prove2me | Theorems.hex_d1.hex_e8.Thm_GlobalTheory_CompanionTheory_CupRep_bd_cup
-- name    : GlobalTheory.CompanionTheory.CupRep.bd_cup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:09:19.623308+00:00
-- url     : https://prove2.me/theorems/d1e81a6b-9c65-5c16-bf2f-e18fbff84ea1
-- title:
--   Cup Rep: bd cup
-- statement:
--   The Cup Rep construction uses the bd cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupListRepresentativeOfForms.lean#L181-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupListRepresentativeOfForms.lean#L181-L197

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupRep
open GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
  (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)

theorem GlobalTheory.CompanionTheory.CupRep.bd_cup (hF : IsFil Φ Fil) (m : ℕ) (g : CH.Cn (CH.modF Φ.A) m) (hg : IsBd Fil m g)
    (l : CH.Cn (CH.modF Φ.A) 1) (hl : l ∈ FC (Fil ((1 : ℕ) : ℤ)) 1)
    (hdl : CH.d (CH.modF Φ.A) 1 l ∈ FC (Fil ((1 + 1 : ℕ) : ℤ)) (1 + 1)) :
    ∃ H : CH.Cn (CH.modF Φ.A) m, H ∈ FC (Fil ((m + 1 : ℕ) : ℤ)) m ∧
      (CH.mulP Φ.A).cupC (rfl : m + 1 = m + 1) g l - CH.d (CH.modF Φ.A) m H ∈ FC (Fil ((m + 1 + 1 : ℕ) : ℤ)) (m + 1) := by sorry
