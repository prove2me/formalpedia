-- Prove2me | Theorems.hex_88.hex_d6.Thm_GlobalTheory_ToricRational_modF_mem
-- name    : GlobalTheory.ToricRational.modF_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:57:45.560182+00:00
-- url     : https://prove2.me/theorems/88d6ac64-e8f5-53b8-9cb5-2191a6e06895
-- title:
--   Toric Rational: mod F mem
-- statement:
--   The Toric Rational construction uses the mod F mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValApplySubLtOne.lean#L305-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValApplySubLtOne.lean#L305-L313

import Mathlib
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_b4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVR
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_6f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValApplySubLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual GlobalTheory.CMVal GlobalTheory.HeckeGal IsLocalRing
open GlobalTheory GlobalTheory.ToricRational
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.ToricRational.modF_mem (M : Subfield ℂ) (y : (Af E)ˣ) : ((modF y : ℝ) : ℂ) ∈ M := by sorry
