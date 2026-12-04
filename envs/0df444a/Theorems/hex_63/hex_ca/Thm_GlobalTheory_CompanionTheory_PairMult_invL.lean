-- Prove2me | Theorems.hex_63.hex_ca.Thm_GlobalTheory_CompanionTheory_PairMult_invL
-- name    : GlobalTheory.CompanionTheory.PairMult.invL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:05:39.906597+00:00
-- url     : https://prove2.me/theorems/63ca0818-235e-5baf-8135-844d84686bb1
-- title:
--   Pair Mult: inv L
-- statement:
--   The Pair Mult construction uses the inv L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdFamL.lean#L136-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdFamL.lean#L136-L191

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_a2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdFamL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PairMult.invL : InvL := by sorry
