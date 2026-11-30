-- Prove2me | Theorems.hex_78.hex_a6.Thm_GlobalTheory_IotaDet_padic_injective
-- name    : GlobalTheory.IotaDet.padic_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:42:38.945344+00:00
-- url     : https://prove2.me/theorems/78a6947a-ad4a-41c8-8211-5f621172ffeb
-- title:
--   Iota Det: padic injective
-- statement:
--   The Iota Det construction uses the padic injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L454-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L454-L461

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet

theorem GlobalTheory.IotaDet.padic_injective {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [CharZero C] (j : ℤ_[p] →+* C) :
    Function.Injective j := by sorry
