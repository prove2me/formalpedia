-- Prove2me | Theorems.hex_a6.hex_17.Thm_GlobalTheory_CompanionTheory_OneSurjC_colEx
-- name    : GlobalTheory.CompanionTheory.OneSurjC.colEx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:35:01.153561+00:00
-- url     : https://prove2.me/theorems/a61710e0-4a13-541c-9ccf-bac6fe1d27e8
-- title:
--   One Surj C: col Ex
-- statement:
--   The One Surj C construction uses the col Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L313-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L313-L318

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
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
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.OneSurjC.colEx (A : Sy.{w} R ι) {a : ℕ} (oA : A.One a) (s : ℕ) (hs : s ≠ a) (p : ℕ) (y : (cc A).dcx.X p s)
    (hy : (cc A).dcx.dv p s y = 0) : y ∈ ((cc A).dcx.col p).B s := by sorry
