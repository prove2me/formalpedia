-- Prove2me | Theorems.hex_96.hex_d5.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_tv_d
-- name    : CrystallineSemistableComparison.Onto.FormUniqueness.tv_d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:00:22.417526+00:00
-- url     : https://prove2.me/theorems/96d5e87e-4edc-5269-ac86-faa68993a443
-- title:
--   Form Uniqueness: tv d
-- statement:
--   The Form Uniqueness construction uses the tv d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormUniq.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormUniq.lean#L47-L50

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_00.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe u v
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormUniqueness
open CrystallineSemistableComparison.Onto Pb HT CH
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable (A : C ⥤ CommAlgCat.{0} R)

theorem CrystallineSemistableComparison.Onto.FormUniqueness.tv_d {p m : ℕ} (s : ComposableArrows C m) (f : Cn (modF A) p) (g : Fin (p + 2) → Fin (m + 1)) (hg : Monotone g) :
    tv A s (d (modF A) p f) g hg = ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
      tv A s f (g ∘ i.succAbove) (hg.comp (Fin.strictMono_succAbove i).monotone) := by sorry
