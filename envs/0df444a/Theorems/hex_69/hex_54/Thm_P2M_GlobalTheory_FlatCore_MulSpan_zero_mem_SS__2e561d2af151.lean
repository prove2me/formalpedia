-- Prove2me | Theorems.hex_69.hex_54.Thm_P2M_GlobalTheory_FlatCore_MulSpan_zero_mem_SS__2e561d2af151
-- name    : P2M_GlobalTheory_FlatCore_MulSpan_zero_mem_SS__2e561d2af151
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:16:24.791972+00:00
-- url     : https://prove2.me/theorems/695455f1-4f43-51e3-9c4f-fab545394a11
-- title:
--   P2 M Global Theory Flat Core Mul Span zero mem SS  2e561d2af151: P2 M Global Theory Flat Core Mul Span zero mem SS  2e561d2af151
-- statement:
--   The P2 M Global Theory Flat Core Mul Span zero mem SS  2e561d2af151 construction uses the P2 M Global Theory Flat Core Mul Span zero mem SS  2e561d2af151 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizontalGeneratorZpowMulCuspFormMemSpan.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizontalGeneratorZpowMulCuspFormMemSpan.lean#L17-L21

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_33.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizGenZpowMulMemSS
import Definitions.hex_2c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsComponentFiniteDimensionalAndSpanned
import Definitions.hex_59.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalGeneratorZpowMulCuspFormMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatCore GlobalTheory.FlatCore.MulSpan
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
  GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem P2M_GlobalTheory_FlatCore_MulSpan_zero_mem_SS__2e561d2af151 (X : Data E r) (la : Wt X.Ψ r) : (0 : Frame X.Ψ r → ℂ) ∈ X.SS la := by sorry

alias «GlobalTheory».«FlatCore».«MulSpan».«zero_mem_SS'» := P2M_GlobalTheory_FlatCore_MulSpan_zero_mem_SS__2e561d2af151
