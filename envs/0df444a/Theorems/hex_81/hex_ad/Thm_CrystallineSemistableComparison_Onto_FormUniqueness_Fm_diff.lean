-- Prove2me | Theorems.hex_81.hex_ad.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_Fm_diff
-- name    : CrystallineSemistableComparison.Onto.FormUniqueness.Fm_diff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:01:02.956203+00:00
-- url     : https://prove2.me/theorems/81adcee6-a883-5a47-adea-3de7cdc47084
-- title:
--   Form Uniqueness: Fm diff
-- statement:
--   The Form Uniqueness construction uses the Fm diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormUniq.lean#L192-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormUniq.lean#L192-L267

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

theorem CrystallineSemistableComparison.Onto.FormUniqueness.Fm_diff (ℓ₀ ℓ₀' : Cn (modF (AF q V)) 0) (hw₀ : InF q V 1 (ℓ₀' - ℓ₀)) (hd₀' : InF q V 1 (d _ 0 ℓ₀')) :
    ∀ (m : ℕ) (ℓ ℓ' : Fin (m + 1) → Cn (modF (AF q V)) 0), (∀ j, InF q V 1 (d _ 0 (ℓ j))) →
      (∀ j, InF q V 1 (d _ 0 (ℓ' j))) → (∀ j, InF q V 1 (ℓ' j - ℓ j)) →
      ∃ (h : Cn (modF (AF q V)) m) (r : Cn (modF (AF q V)) (m + 1)),
        Fm (AF q V) ℓ₀' (m + 1) ℓ' - Fm (AF q V) ℓ₀ (m + 1) ℓ = d _ m h + r ∧ InF q V (m + 1) h ∧ InF q V (m + 2) r := by sorry
