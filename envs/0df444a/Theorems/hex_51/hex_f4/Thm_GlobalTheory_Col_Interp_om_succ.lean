-- Prove2me | Theorems.hex_51.hex_f4.Thm_GlobalTheory_Col_Interp_om_succ
-- name    : GlobalTheory.Col.Interp.om_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:34:29.884947+00:00
-- url     : https://prove2.me/theorems/51f4c3d4-ac9c-423d-b46e-add80c120c6a
-- title:
--   Interp: om succ
-- statement:
--   The Interp construction uses the om succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/XMulMemSpanOfColemanLevels.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/XMulMemSpanOfColemanLevels.lean#L29-L31

import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_3c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_XMulMemSpanOfColemanLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Interp
variable {R : Type} [CommRing R]

theorem GlobalTheory.Col.Interp.om_succ (p n : ℕ) (hp : p.Prime) :
    (1 + X : PowerSeries R) ^ (p ^ (n + 1)) - 1 = cyc R p (n + 1) * ((1 + X : PowerSeries R) ^ (p ^ n) - 1) := by sorry
