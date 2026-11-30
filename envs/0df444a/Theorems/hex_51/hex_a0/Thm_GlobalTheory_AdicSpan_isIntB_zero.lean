-- Prove2me | Theorems.hex_51.hex_a0.Thm_GlobalTheory_AdicSpan_isIntB_zero
-- name    : GlobalTheory.AdicSpan.isIntB_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:11.340124+00:00
-- url     : https://prove2.me/theorems/51a0a3f5-ae96-5500-b54a-d1a54f66308a
-- title:
--   Adic Span: is Int B zero
-- statement:
--   The Adic Span construction uses the is Int B zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntBTmulBasis.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntBTmulBasis.lean#L15-L16

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.AdicSpan

theorem GlobalTheory.AdicSpan.isIntB_zero (v : HeightOneSpectrum ℤ) {M : Type} [AddCommGroup M] [Module ℚ M] {κ : Type}
    (b : Module.Basis κ ℚ M) : IsIntB v b 0 := by sorry
