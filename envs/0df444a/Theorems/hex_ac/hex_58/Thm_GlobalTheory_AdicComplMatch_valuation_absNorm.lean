-- Prove2me | Theorems.hex_ac.hex_58.Thm_GlobalTheory_AdicComplMatch_valuation_absNorm
-- name    : GlobalTheory.AdicComplMatch.valuation_absNorm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:10:53.397871+00:00
-- url     : https://prove2.me/theorems/ac58432a-668f-5bb5-9290-04b41fd5110e
-- title:
--   Adic Compl Match: valuation abs Norm
-- statement:
--   The Adic Compl Match construction uses the valuation abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIsComplIsUnif.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIsComplIsUnif.lean#L29-L41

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

theorem GlobalTheory.AdicComplMatch.valuation_absNorm (h : ((Ideal.absNorm P.asIdeal : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) :
    P.valuation E ((Ideal.absNorm P.asIdeal : ℕ) : E) = WithZero.exp (-1 : ℤ) := by sorry
