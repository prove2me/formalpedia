-- Prove2me | Theorems.hex_c1.hex_91.Thm_GlobalTheory_T_twisting_sheaf_base_change
-- name    : GlobalTheory.T.twisting_sheaf_base_change
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:40:45.24564+00:00
-- url     : https://prove2.me/theorems/c1912eed-22d3-53f4-ad50-222f3a4dd1f0
-- title:
--   T: twisting sheaf base change
-- statement:
--   The T construction uses the twisting sheaf base change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistingSheafBaseChangeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistingSheafBaseChangeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a6.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistingSheafBaseChange
import Mathlib
import Definitions.hex_2e.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsTautologicalLineAt
import Definitions.hex_9b.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistingSheafBaseChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twisting_sheaf_base_change : ∀ {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {X : Scheme.{0}} (p : X ⟶ Sp R) (D : E.LineData X), IsTautologicalLine p D → IsTautologicalLine (pullback.snd p (spMap φ)) (D.pb (pullback.fst p (spMap φ))) := by sorry
