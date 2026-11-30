-- Prove2me | Theorems.hex_50.hex_88.Thm_GlobalTheory_ColEx_ev_of_mem_pow
-- name    : GlobalTheory.ColEx.ev_of_mem_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:35.317089+00:00
-- url     : https://prove2.me/theorems/5088e0a3-0ee3-4cf1-9fe8-ec7fd2467373
-- title:
--   Col Ex: ev of mem pow
-- statement:
--   The Col Ex construction uses the ev of mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneAddXPowSubOneMem.lean#L103-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneAddXPowSubOneMem.lean#L103-L138

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_45.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_XMulMemSpanOfColemanLevelsStatement
import Definitions.hex_82.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorIterateSuccCongrFrobeniusStatement
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvNormOpEqNrmStatement
import Definitions.hex_b8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsColemanLevelRingBasisOneAddXPowStatement
import Definitions.hex_72.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsAdicCompleteComapConstantCoeff
import Definitions.hex_97.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneAddXPowSubOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.ColEx

theorem GlobalTheory.ColEx.ev_of_mem_pow : ∀ (R : Type) [CommRing R] (p m N : ℕ) [Fact p.Prime] (g : PowerSeries R), g ∈ ((Ideal.span {(p : R)}).comap (constantCoeff (R := R))) ^ (p ^ m * N) → ∃ y : PowerSeries R, ev R p m g = ev R p m ((p : PowerSeries R) ^ N * y) := by sorry
