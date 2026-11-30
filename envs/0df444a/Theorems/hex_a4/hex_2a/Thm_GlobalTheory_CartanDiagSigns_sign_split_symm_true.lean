-- Prove2me | Theorems.hex_a4.hex_2a.Thm_GlobalTheory_CartanDiagSigns_sign_split_symm_true
-- name    : GlobalTheory.CartanDiagSigns.sign_split_symm_true
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:16:31.576105+00:00
-- url     : https://prove2.me/theorems/a42aa602-2322-5f6f-806b-06e862d52e6b
-- title:
--   Cartan Diag Signs: sign split symm true
-- statement:
--   The Cartan Diag Signs construction uses the sign split symm true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CartanOffBlockSubmatrix.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CartanOffBlockSubmatrix.lean#L31-L37

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_32.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CartanOffBlockSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CartanDiagSigns
open Formalism.BasicNotions.Examples₂.CD

theorem GlobalTheory.CartanDiagSigns.sign_split_symm_true {n : ℕ} (ε : Fin n → Bool) (a : {i // ε i = true}) :
    (e0 ε).symm a.1 = Sum.inl (Fintype.equivFin {i // ε i = true} a) := by sorry
