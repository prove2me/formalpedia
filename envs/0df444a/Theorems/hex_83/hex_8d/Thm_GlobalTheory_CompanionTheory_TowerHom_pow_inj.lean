-- Prove2me | Theorems.hex_83.hex_8d.Thm_GlobalTheory_CompanionTheory_TowerHom_pow_inj
-- name    : GlobalTheory.CompanionTheory.TowerHom.pow_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:19:27.732946+00:00
-- url     : https://prove2.me/theorems/838d9df8-1456-552f-bab3-b0fbe1a16ed3
-- title:
--   Tower Hom: pow inj
-- statement:
--   The Tower Hom construction uses the pow inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallinePointUniversalLift.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallinePointUniversalLift.lean#L41-L41

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_8c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueLiftOfNilpotent
import Definitions.hex_84.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueHom
import Definitions.hex_2f.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallinePointUniversalLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerHom
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.TowerHom.pow_inj (A : PAlg l) (x y : A.A) (h : x ^ l = y ^ l) : x = y := by sorry
