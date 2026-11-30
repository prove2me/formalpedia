-- Prove2me | Theorems.hex_b4.hex_98.Thm_GlobalTheory_TypeConstTerm_conj_stdMaxRad_le
-- name    : GlobalTheory.TypeConstTerm.conj_stdMaxRad_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:30:53.272138+00:00
-- url     : https://prove2.me/theorems/b498c86a-58a8-576b-938a-5daa0135a0e0
-- title:
--   Type Const Term: conj std Max Rad le
-- statement:
--   The Type Const Term construction uses the conj std Max Rad le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypeIdempotentConstantTermVanish.lean#L67-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypeIdempotentConstantTermVanish.lean#L67-L91

import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_9e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRepSubgroupEqZero
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_29.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemStdMaxParabolicOfBlockParabolicLeConjStatement
import Definitions.hex_93.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadicalStatement
import Definitions.hex_fd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReductionMaxCompactInterConjRadicalContainsConjStatement
import Definitions.hex_16.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralCompactOpenTypeIdempotentUnipotentEqZeroStatement
import Definitions.hex_4e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentConstantTermVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic
noncomputable section
open GlobalTheory GlobalTheory.TypeConstTerm

theorem GlobalTheory.TypeConstTerm.conj_stdMaxRad_le (F : Type) [Field F] {r a b : ℕ} (h : a + b = r) (P N : Subgroup (GL (Fin r) F))
    (hPN : IsParabRad P N) (g₀ : GL (Fin r) F) (hP : P ≤ conjBy g₀ (stdMaxParab F h)) :
    conjBy g₀ (stdMaxRad F h) ≤ N := by sorry
