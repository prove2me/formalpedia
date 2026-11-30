-- Prove2me | Theorems.hex_4d.hex_3c.Thm_GlobalTheory_CompanionTheory_Jp_AvgRes_level_square_congruence_le_reduction_ker
-- name    : GlobalTheory.CompanionTheory.Jp.AvgRes.level_square_congruence_le_reduction_ker
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:03:43.845+00:00
-- url     : https://prove2.me/theorems/4d3c333e-3bb5-51ee-bfec-16119bc4eca7
-- title:
--   Avg Res: level square congruence le reduction ker
-- statement:
--   The Avg Res construction uses the level square congruence le reduction ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageOverMaximalCompactResidue.lean#L65-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageOverMaximalCompactResidue.lean#L65-L88

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_22.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundednessStatement
import Definitions.hex_e6.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageOverMaximalCompactResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.AvgRes
variable {O : Type} [CommRing O] [IsLocalRing O]

theorem GlobalTheory.CompanionTheory.Jp.AvgRes.level_square_congruence_le_reduction_ker (n : ℕ) {ϖ : O} (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O) :
    Gam2 (n := n) ϖ ≤ (resK (n := n) (O := O)).ker := by sorry
