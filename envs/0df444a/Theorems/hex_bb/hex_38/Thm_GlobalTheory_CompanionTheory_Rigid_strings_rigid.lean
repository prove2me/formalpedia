-- Prove2me | Theorems.hex_bb.hex_38.Thm_GlobalTheory_CompanionTheory_Rigid_strings_rigid
-- name    : GlobalTheory.CompanionTheory.Rigid.strings_rigid
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:04:04.803056+00:00
-- url     : https://prove2.me/theorems/bb383646-2e19-590d-9495-bb31a3908d77
-- title:
--   Rigid: strings rigid
-- statement:
--   The Rigid construction uses the strings rigid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultisetOfStringsDeterminesPointsDegrees.lean#L91-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultisetOfStringsDeterminesPointsDegrees.lean#L91-L105

import Mathlib
import Definitions.hex_e5.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_StringsTwo
import Definitions.hex_ed.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultisetOfStringsDeterminesPointsDegrees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DiscSpec
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rigid

theorem GlobalTheory.CompanionTheory.Rigid.strings_rigid {X ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → X) (d : ι → ℕ) (p' : κ → X)
    (d' : κ → ℕ) (hd : ∀ i, 1 ≤ d i) (hd' : ∀ j, 1 ≤ d' j)
    (h : GlobalTheory.Rigid.strings p d = GlobalTheory.Rigid.strings p' d') :
    ∃ s : ι ≃ κ, ∀ i, p i = p' (s i) ∧ d i = d' (s i) := by sorry
