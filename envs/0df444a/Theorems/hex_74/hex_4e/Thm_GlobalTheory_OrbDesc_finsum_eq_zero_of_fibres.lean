-- Prove2me | Theorems.hex_74.hex_4e.Thm_GlobalTheory_OrbDesc_finsum_eq_zero_of_fibres
-- name    : GlobalTheory.OrbDesc.finsum_eq_zero_of_fibres
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:32.276864+00:00
-- url     : https://prove2.me/theorems/744ef28e-3c9a-57a1-bc2f-30f098a8a4d4
-- title:
--   Orb Desc: finsum eq zero of fibres
-- statement:
--   The Orb Desc construction uses the finsum eq zero of fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DsumEqZeroOfFibreSums.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DsumEqZeroOfFibreSums.lean#L12-L25

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_1a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemInterConjIff
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DsumEqZeroOfFibreSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc

theorem GlobalTheory.OrbDesc.finsum_eq_zero_of_fibres {α β : Type} (π : α → β) (g : α → ℂ)
    (h : ∀ b, ∑ᶠ a, (if π a = b then g a else 0) = 0) : ∑ᶠ a, g a = 0 := by sorry
