-- Prove2me | Theorems.hex_61.hex_3e.Thm_GlobalTheory_CompanionTheory_Cone_HU_gr_neg
-- name    : GlobalTheory.CompanionTheory.Cone.HU_gr_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:30.549247+00:00
-- url     : https://prove2.me/theorems/613e5885-d450-5694-9b18-076eac857b2b
-- title:
--   Cone: HU gr neg
-- statement:
--   The Cone construction uses the HU gr neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThickeningGradedVanishNegative.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThickeningGradedVanishNegative.lean#L33-L38

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_d0.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningGradedVanishNegative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Cone
universe w v u

theorem GlobalTheory.CompanionTheory.Cone.HU_gr_neg {b : Base} (L : b.Fun) (Q : ObjectProperty (Thick L)) (r : ℤ) (hr : r < 0) (j : ℕ) :
    Subsingleton (HU (gr (Φ := thP L) (thFil L) r) Q j) := by sorry
