-- Prove2me | Theorems.hex_57.hex_d9.Thm_GlobalTheory_CompanionTheory_GunrNuBound_not_mem_lev_one
-- name    : GlobalTheory.CompanionTheory.GunrNuBound.not_mem_lev_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:12:48.569853+00:00
-- url     : https://prove2.me/theorems/57d96def-91b9-578b-8bb0-0e10bca16aac
-- title:
--   Gunr Nu Bound: not mem lev one
-- statement:
--   The Gunr Nu Bound construction uses the not mem lev one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L11-L13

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

theorem GlobalTheory.CompanionTheory.GunrNuBound.not_mem_lev_one {ϖ a : R} (h : ¬ ϖ ∣ a) : a ∉ lev ϖ 1 := by sorry
