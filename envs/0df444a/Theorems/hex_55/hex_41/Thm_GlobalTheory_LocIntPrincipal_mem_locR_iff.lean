-- Prove2me | Theorems.hex_55.hex_41.Thm_GlobalTheory_LocIntPrincipal_mem_locR_iff
-- name    : GlobalTheory.LocIntPrincipal.mem_locR_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:10.67167+00:00
-- url     : https://prove2.me/theorems/554146de-0d42-5189-9201-6107b7717651
-- title:
--   Loc Int Principal: mem loc R iff
-- statement:
--   The Loc Int Principal construction uses the mem loc R iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorLocalizedIntegersIdealInField.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorLocalizedIntegersIdealInField.lean#L31-L46

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_cf.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorLocalizedIntegersIdealInField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LocIntPrincipal
variable (L : Type) [Field L] [NumberField L] (v : HeightOneSpectrum ℤ)

theorem GlobalTheory.LocIntPrincipal.mem_locR_iff (c : L) :
    c ∈ locR L v ↔ ∃ s : ℤ, s ∉ v.asIdeal ∧ IsIntegral ℤ ((s : L) * c) := by sorry
