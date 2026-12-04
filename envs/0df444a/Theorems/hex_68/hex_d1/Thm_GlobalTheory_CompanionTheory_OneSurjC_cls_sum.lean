-- Prove2me | Theorems.hex_68.hex_d1.Thm_GlobalTheory_CompanionTheory_OneSurjC_cls_sum
-- name    : GlobalTheory.CompanionTheory.OneSurjC.cls_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:34:59.121832+00:00
-- url     : https://prove2.me/theorems/68d1e70e-b08d-5628-bfb7-aa592ee77f7a
-- title:
--   One Surj C: cls sum
-- statement:
--   The One Surj C construction uses the cls sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L320-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L320-L329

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

theorem GlobalTheory.CompanionTheory.OneSurjC.cls_sum {C : Cx.{w} R} {a : ℕ} {κ : Type} [Fintype κ] (c : κ → ℤ) (v : κ → C.X a) (hv : ∀ k, C.d a (v k) = 0)
    (h : C.d a (∑ k, c k • v k) = 0) : C.cls (∑ k, c k • v k) h = ∑ k, c k • C.cls (v k) (hv k) := by sorry
