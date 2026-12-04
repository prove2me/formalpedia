-- Prove2me | Theorems.hex_87.hex_1b.Thm_GlobalTheory_CompanionTheory_GunrNuBound_bf_add_left
-- name    : GlobalTheory.CompanionTheory.GunrNuBound.bf_add_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:12:52.857623+00:00
-- url     : https://prove2.me/theorems/871bbccb-2af3-550c-8a2b-63f6ba6e97be
-- title:
--   Gunr Nu Bound: bf add left
-- statement:
--   The Gunr Nu Bound construction uses the bf add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L35-L37

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_48.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardHermitianMatricesModPow
import Definitions.hex_58.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityBoundUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.PfSWUS.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrNuBound
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.GunrNuBound.bf_add_left (σ : R →+* R) {n : ℕ} (H : Matrix (Fin n) (Fin n) R) (w w' z : Fin n → R) :
    bf σ H (w + w') z = bf σ H w z + bf σ H w' z := by sorry
