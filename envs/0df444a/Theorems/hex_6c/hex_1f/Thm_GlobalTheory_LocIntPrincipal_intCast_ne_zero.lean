-- Prove2me | Theorems.hex_6c.hex_1f.Thm_GlobalTheory_LocIntPrincipal_intCast_ne_zero
-- name    : GlobalTheory.LocIntPrincipal.intCast_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:16.274849+00:00
-- url     : https://prove2.me/theorems/6c1fa1ad-a5de-4a0c-8af5-bab9063399e2
-- title:
--   Loc Int Principal: int Cast ne zero
-- statement:
--   The Loc Int Principal construction uses the int Cast ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorLocalizedIntegersIdealInField.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorLocalizedIntegersIdealInField.lean#L25-L29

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

theorem GlobalTheory.LocIntPrincipal.intCast_ne_zero {s : ℤ} (hs : s ∉ v.asIdeal) : (s : L) ≠ 0 := by sorry
