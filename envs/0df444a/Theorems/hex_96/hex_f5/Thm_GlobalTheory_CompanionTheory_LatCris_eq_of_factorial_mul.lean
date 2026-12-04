-- Prove2me | Theorems.hex_96.hex_f5.Thm_GlobalTheory_CompanionTheory_LatCris_eq_of_factorial_mul
-- name    : GlobalTheory.CompanionTheory.LatCris.eq_of_factorial_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:21:12.07735+00:00
-- url     : https://prove2.me/theorems/96f5511a-7d8b-56bc-a400-0c7ebe2e45fa
-- title:
--   Lat Cris: eq of factorial mul
-- statement:
--   The Lat Cris construction uses the eq of factorial mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisMemLatticeSub.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisMemLatticeSub.lean#L17-L30

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_7e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSub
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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCris

theorem GlobalTheory.CompanionTheory.LatCris.eq_of_factorial_mul {B : Type} [CommRing B] [Algebra ℚ B] {l : ℕ} (hl : l ≠ 0) (M n : ℕ)
    {D b : B} (h : (n.factorial : B) * D = b ^ n) :
    D = (l : B) ^ (M * n) * (((n.factorial : ℚ))⁻¹ • (((l : ℚ) ^ M)⁻¹ • b) ^ n) := by sorry
