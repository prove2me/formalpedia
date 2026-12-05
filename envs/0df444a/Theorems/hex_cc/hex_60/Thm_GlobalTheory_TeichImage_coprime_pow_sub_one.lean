-- Prove2me | Theorems.hex_cc.hex_60.Thm_GlobalTheory_TeichImage_coprime_pow_sub_one
-- name    : GlobalTheory.TeichImage.coprime_pow_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:39:34.923604+00:00
-- url     : https://prove2.me/theorems/cc6050f3-77a5-55fe-8fdf-63ebcdbc1a78
-- title:
--   Teich Image: coprime pow sub one
-- statement:
--   The Teich Image construction uses the coprime pow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemRangeWittAlgClosureOfBoundedRingHom.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemRangeWittAlgClosureOfBoundedRingHom.lean#L12-L19

import Mathlib
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_f4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemRangeWittAlgClosureOfBoundedRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TeichImage
variable {p : ℕ} [hp : Fact p.Prime]

theorem GlobalTheory.TeichImage.coprime_pow_sub_one {n : ℕ} (hn : 0 < n) : Nat.Coprime (p ^ n - 1) p := by sorry
