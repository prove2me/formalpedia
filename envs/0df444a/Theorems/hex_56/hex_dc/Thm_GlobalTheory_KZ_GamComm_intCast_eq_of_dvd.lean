-- Prove2me | Theorems.hex_56.hex_dc.Thm_GlobalTheory_KZ_GamComm_intCast_eq_of_dvd
-- name    : GlobalTheory.KZ.GamComm.intCast_eq_of_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T13:25:49.959101+00:00
-- url     : https://prove2.me/theorems/56dc20cb-45d8-54be-9ac3-fc45fd2acc2c
-- title:
--   Gam Comm: int Cast eq of dvd
-- statement:
--   The Gam Comm construction uses the int Cast eq of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisCommutesHeckeAction.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisCommutesHeckeAction.lean#L12-L13

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_0a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSet
import Definitions.hex_4e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjLevelElemExponentShimura
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
import Definitions.hex_9c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisCommutesHeckeAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GamComm

theorem GlobalTheory.KZ.GamComm.intCast_eq_of_dvd {K M : ℕ} (hK : K ∣ M) {x y : ℤ} (h : (x : ZMod M) = y) : (x : ZMod K) = y := by sorry
