-- Prove2me | Theorems.hex_c8.hex_ea.Thm_GlobalTheory_CompanionTheory_LocCmp_mid_bij
-- name    : GlobalTheory.CompanionTheory.LocCmp.mid_bij
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:34:54.656435+00:00
-- url     : https://prove2.me/theorems/c8eacde9-b386-55b2-b16c-03c658b6ca42
-- title:
--   Loc Cmp: mid bij
-- statement:
--   The Loc Cmp construction uses the mid bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHBijOfRes.lean#L168-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHBijOfRes.lean#L168-L169

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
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
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
variable (m : QMor Φ Φ' c) (B : IdF Φ'.A) (hB : ∀ T, c.S T ≤ B.S T) {d : ℕ} {E : Frame Φ (d + 1)} {E' : Frame Φ' (d + 1)}
  {e : E.D ⟶ m.G.obj E'.D} (he : m.Fr E E' e) (Q : Poly Φ) (Q' : Poly Φ')

theorem GlobalTheory.CompanionTheory.LocCmp.mid_bij (n : ℕ) : Function.Bijective ((cutO m B hB he).pull n) ↔ Function.Bijective ((mid m B hB he Q Q').pull n) := by sorry
