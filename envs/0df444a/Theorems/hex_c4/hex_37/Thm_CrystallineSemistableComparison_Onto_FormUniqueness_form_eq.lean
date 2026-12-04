-- Prove2me | Theorems.hex_c4.hex_37.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_form_eq
-- name    : CrystallineSemistableComparison.Onto.FormUniqueness.form_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:59:53.624856+00:00
-- url     : https://prove2.me/theorems/c437f06e-58e2-53ba-8265-3d27eaeb391d
-- title:
--   Form Uniqueness: form eq
-- statement:
--   The Form Uniqueness construction uses the form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormUniq.lean#L371-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormUniq.lean#L371-L381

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
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens)
variable {q V}

theorem CrystallineSemistableComparison.Onto.FormUniqueness.form_eq (Λ : Lifts q V) {a : ℕ} (g₀ : Sec q V) (g : Fin a → Sec q V)
    (s : ComposableArrows (inU q V).FullSubcategory a) :
    Λ.form g₀ g s = (FL q V Λ g₀ g s : (s.obj (Fin.last a)).obj.B) := by sorry
