-- Prove2me | Theorems.hex_58.hex_cf.Thm_CrystallineSemistableComparison_Pb_sq_sub
-- name    : CrystallineSemistableComparison.Pb.sq_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:35:05.675499+00:00
-- url     : https://prove2.me/theorems/58cfb3bf-d3dc-5b6a-bcb1-11f90e14568e
-- title:
--   Pb: sq sub
-- statement:
--   The Pb construction uses the sq sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalisationLadders/VanishingOfLadder.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalisationLadders/VanishingOfLadder.lean#L16-L24

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_5b.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingShortExactStatement
import Definitions.hex_48.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingOfTrivialFrameStatement
import Definitions.hex_0e.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_VanishingOfLadder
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
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb

theorem CrystallineSemistableComparison.Pb.sq_sub {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R} (a b : IdF A) (T : C)
    (h : a.S T ≤ b.S T) : Subsingleton ((sq a b).obj T) := by sorry
