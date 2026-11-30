-- Prove2me | Theorems.hex_78.hex_4d.Thm_GlobalTheory_AdicSpan_exists_int_smul_isIntB
-- name    : GlobalTheory.AdicSpan.exists_int_smul_isIntB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:06:58.957298+00:00
-- url     : https://prove2.me/theorems/784d0fbd-0fb0-58ef-ba75-6f77ee03d427
-- title:
--   Adic Span: exists int smul is Int B
-- statement:
--   The Adic Span construction uses the exists int smul is Int B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntSmulIsAdicIntegralInTensorBasis.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntSmulIsAdicIntegralInTensorBasis.lean#L16-L27

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_a6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntSmulIsAdicIntegralInTensorBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AdicSpan

theorem GlobalTheory.AdicSpan.exists_int_smul_isIntB : ∀ (M : Type) [AddCommGroup M] [Module ℚ M] (κ : Type) (b : Module.Basis κ ℚ M)
    (v : HeightOneSpectrum ℤ) (y : v.adicCompletion ℚ ⊗[ℚ] M), ∃ D : ℤ, D ≠ 0 ∧ IsIntB v b (D • y) := by sorry
