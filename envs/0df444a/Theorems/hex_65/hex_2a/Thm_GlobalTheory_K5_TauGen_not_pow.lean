-- Prove2me | Theorems.hex_65.hex_2a.Thm_GlobalTheory_K5_TauGen_not_pow
-- name    : GlobalTheory.K5.TauGen.not_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:01:46.676909+00:00
-- url     : https://prove2.me/theorems/652af513-73a9-41c6-b982-6833b57ee229
-- title:
--   Tau Gen: not pow
-- statement:
--   The Tau Gen construction uses the not pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTopologicalGeneratorTauTower.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTopologicalGeneratorTauTower.lean#L11-L13

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_d8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QNotPthPowInClosureAlgebraicPadicIntStatement
import Definitions.hex_84.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTopologicalGeneratorTauTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TauGen

theorem GlobalTheory.K5.TauGen.not_pow : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
    ∀ b ∈ Subfield.closure (Set.range (algebraMap (O0 p) Ω) ∪ {x | IsAlgZp p x}),
      b ^ p ≠ algebraMap (O0 p) Ω (qO p) := by sorry
