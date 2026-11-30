-- Prove2me | Theorems.hex_57.hex_7a.Thm_GlobalTheory_KZ_BettiB_gam_fg
-- name    : GlobalTheory.KZ.BettiB.gam_fg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:45:32.961323+00:00
-- url     : https://prove2.me/theorems/577a214d-dadf-5de9-b3ff-9e244cfda0d0
-- title:
--   Betti B: gam fg
-- statement:
--   The Betti B construction uses the gam fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GammaOneGammaZeroHomogeneousCocyclesFinite.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GammaOneGammaZeroHomogeneousCocyclesFinite.lean#L8-L15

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

theorem GlobalTheory.KZ.BettiB.gam_fg (N l : ℕ) [Fact l.Prime] (hN : 0 < N) : Group.FG (Gam N l) := by sorry
