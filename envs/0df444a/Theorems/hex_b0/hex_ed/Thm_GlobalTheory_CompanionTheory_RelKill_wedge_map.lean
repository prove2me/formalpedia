-- Prove2me | Theorems.hex_b0.hex_ed.Thm_GlobalTheory_CompanionTheory_RelKill_wedge_map
-- name    : GlobalTheory.CompanionTheory.RelKill.wedge_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:00:29.941399+00:00
-- url     : https://prove2.me/theorems/b0edc3a6-f1fb-5b85-98b1-1e4331ba7ba5
-- title:
--   Rel Kill: wedge map
-- statement:
--   The Rel Kill construction uses the wedge map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L204-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L204-L217

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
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
variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

theorem GlobalTheory.CompanionTheory.RelKill.wedge_map (hFL : FormLaws) {a : ℕ} (φ : A →ₐ[K] B) (f : A) (w : Om K A a →ₗ[A] Om K A (a + 1))
    (w' : Om K B a →ₗ[B] Om K B (a + 1))
    (hw : ∀ g₀ (g : Fin a → A), w (form K g₀ g) = form K g₀ (Fin.cons f g))
    (hw' : ∀ g₀ (g : Fin a → B), w' (form K g₀ g) = form K g₀ (Fin.cons (φ f) g)) (ω : Om K A a) :
    omMap φ (a + 1) (w ω) = w' (omMap φ a ω) := by sorry
