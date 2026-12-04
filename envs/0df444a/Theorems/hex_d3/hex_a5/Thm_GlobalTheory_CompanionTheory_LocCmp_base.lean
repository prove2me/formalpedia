-- Prove2me | Theorems.hex_d3.hex_a5.Thm_GlobalTheory_CompanionTheory_LocCmp_base
-- name    : GlobalTheory.CompanionTheory.LocCmp.base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:34:54.614381+00:00
-- url     : https://prove2.me/theorems/d3a577e5-e29c-5031-ae9b-3714e7d13db7
-- title:
--   Loc Cmp: base
-- statement:
--   The Loc Cmp construction uses the base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHBijOfRes.lean#L235-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHBijOfRes.lean#L235-L247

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

theorem GlobalTheory.CompanionTheory.LocCmp.base (m : QMor Φ Φ' c) (E : Frame Φ 0) (E' : Frame Φ' 0) (e : E.D ⟶ m.G.obj E'.D) (B : IdF Φ'.A)
    (hB : ∀ T, c.S T ≤ B.S T)
    (hb : Function.Bijective fun x : Φ.A.obj E.D => (m.o B hB).τ E'.D ((Φ.A.map e).hom x)) (j : ℕ) :
    Function.Bijective ((m.o B hB).pull j) := by sorry
