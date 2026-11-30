-- Prove2me | Theorems.hex_af.hex_17.Thm_P2M_GlobalTheory_LangWitt_map_add__18fff40fbe13
-- name    : P2M_GlobalTheory_LangWitt_map_add__18fff40fbe13
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:18.163132+00:00
-- url     : https://prove2.me/theorems/af174fb1-4654-56b6-a334-7b22548bc3dd
-- title:
--   P2 M Global Theory Lang Witt map add  18fff40fbe13: P2 M Global Theory Lang Witt map add  18fff40fbe13
-- statement:
--   The P2 M Global Theory Lang Witt map add  18fff40fbe13 construction uses the P2 M Global Theory Lang Witt map add  18fff40fbe13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFrobEqMulField.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFrobEqMulField.lean#L76-L78

import Mathlib
import Definitions.hex_be.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ColMeas
import Definitions.hex_83.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LangXRoot
import Definitions.hex_6c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFrobEqMulField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.LangWitt
open Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
local notation "𝕎" => WittVector p
variable [IsAlgClosed k]

theorem P2M_GlobalTheory_LangWitt_map_add__18fff40fbe13 {R S : Type} [Ring R] [Ring S] (f : R →+* S) {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) R) : (A + B).map f = A.map f + B.map f := by sorry

alias «GlobalTheory».«LangWitt».«map_add'» := P2M_GlobalTheory_LangWitt_map_add__18fff40fbe13
