-- Prove2me | Theorems.hex_85.hex_dd.Thm_GlobalTheory_AdicComplMatch_intAt_iff
-- name    : GlobalTheory.AdicComplMatch.intAt_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:16:52.326134+00:00
-- url     : https://prove2.me/theorems/85dd81b4-2c7c-5a2d-8c54-e9231644ef67
-- title:
--   Adic Compl Match: int At iff
-- statement:
--   The Adic Compl Match construction uses the int At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIsComplIsUnif.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIsComplIsUnif.lean#L15-L27

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_7c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsComplIsUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.AdicComplMatch
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.AdicComplMatch.intAt_iff (a : E) : IntAt P a ↔ P.valuation E a ≤ 1 := by sorry
