-- Prove2me | Theorems.hex_b6.hex_cb.Thm_GlobalTheory_CompanionTheory_PresRho_isAdW_wtPart
-- name    : GlobalTheory.CompanionTheory.PresRho.isAdW_wtPart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:06:43.084765+00:00
-- url     : https://prove2.me/theorems/b6cb9544-8abb-5d40-b061-89d10d701b2f
-- title:
--   Pres Rho: is Ad W wt Part
-- statement:
--   The Pres Rho construction uses the is Ad W wt Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnnihilatorSpannedByWeightVectors.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnnihilatorSpannedByWeightVectors.lean#L20-L25

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_b4.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_EigenvectorsSumZeroEqZero
import Definitions.hex_39.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorSpannedByWeightVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho

theorem GlobalTheory.CompanionTheory.PresRho.isAdW_wtPart {n : ℕ} (x : U n) (w : Fin n → ℤ) : IsAdW w (wtPart x w) := by sorry
