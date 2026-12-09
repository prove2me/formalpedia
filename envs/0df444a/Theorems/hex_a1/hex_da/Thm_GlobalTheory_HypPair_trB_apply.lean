-- Prove2me | Theorems.hex_a1.hex_da.Thm_GlobalTheory_HypPair_trB_apply
-- name    : GlobalTheory.HypPair.trB_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:10:25.657898+00:00
-- url     : https://prove2.me/theorems/a1da6b2d-97dd-5dc1-9815-b043d7518954
-- title:
--   Hyp Pair: tr B apply
-- statement:
--   The Hyp Pair construction uses the tr B apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L225-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L225-L225

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatAnyCharacter
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.LinPair MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.HypPair
variable {k : Type} [Field k] [Invertible (2 : k)] {E : Type} [Field E] [Algebra k E] {c : E →ₐ[k] E} {δ : E}
omit [Invertible (2 : k)]

theorem GlobalTheory.HypPair.trB_apply (u v : Fin 2 → E) : trB c u v = Algebra.trace k E (u 0 * c (v 1) - u 1 * c (v 0)) := by sorry
