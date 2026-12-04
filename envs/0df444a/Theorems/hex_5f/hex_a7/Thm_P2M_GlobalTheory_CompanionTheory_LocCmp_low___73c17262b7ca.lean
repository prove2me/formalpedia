-- Prove2me | Theorems.hex_5f.hex_a7.Thm_P2M_GlobalTheory_CompanionTheory_LocCmp_low___73c17262b7ca
-- name    : P2M_GlobalTheory_CompanionTheory_LocCmp_low___73c17262b7ca
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:34:54.013879+00:00
-- url     : https://prove2.me/theorems/5fa700a8-e2e3-5571-a06b-de900eff688b
-- title:
--   P2 M Global Theory Companion Theory Loc Cmp low   73c17262b7ca: P2 M Global Theory Companion Theory Loc Cmp low   73c17262b7ca
-- statement:
--   The P2 M Global Theory Companion Theory Loc Cmp low   73c17262b7ca construction uses the P2 M Global Theory Companion Theory Loc Cmp low   73c17262b7ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHBijOfRes.lean#L335-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHBijOfRes.lean#L335-L338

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

theorem P2M_GlobalTheory_CompanionTheory_LocCmp_low___73c17262b7ca (m : QMor Φ Φ' c) (B : IdF Φ'.A) (hB : ∀ T, c.S T ≤ B.S T) {d : ℕ} (E : Frame Φ d) (E' : Frame Φ' d)
    (e : E.D ⟶ m.G.obj E'.D) (X : Pt E') (x : Φ.A.obj (m.G.obj X.T)) :
    (low m B hB E E' e).τ X x = (m.o B hB).τ X.T x := by sorry

alias «GlobalTheory».«CompanionTheory».«LocCmp».«low_τ» := P2M_GlobalTheory_CompanionTheory_LocCmp_low___73c17262b7ca
