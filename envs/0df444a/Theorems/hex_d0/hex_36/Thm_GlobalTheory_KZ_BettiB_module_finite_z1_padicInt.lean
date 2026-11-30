-- Prove2me | Theorems.hex_d0.hex_36.Thm_GlobalTheory_KZ_BettiB_module_finite_z1_padicInt
-- name    : GlobalTheory.KZ.BettiB.module_finite_z1_padicInt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:57:10.028573+00:00
-- url     : https://prove2.me/theorems/d036472b-cd69-4162-a2c6-fcded4432725
-- title:
--   Betti B: module finite z1 padic Int
-- statement:
--   The Betti B construction uses the module finite z1 padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GammaOneGammaZeroHomogeneousCocyclesFinite.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GammaOneGammaZeroHomogeneousCocyclesFinite.lean#L17-L39

import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GammaOneGammaZeroHomogeneousCocyclesFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.BettiB

theorem GlobalTheory.KZ.BettiB.module_finite_z1_padicInt : ∀ (N l w : ℕ) [Fact l.Prime], 0 < N → Module.Finite ℤ_[l] (Z1 N l w) := by sorry
