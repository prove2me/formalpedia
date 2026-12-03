-- Prove2me | Theorems.hex_c8.hex_eb.Thm_GlobalTheory_ToricRational_eq_one_of_chars
-- name    : GlobalTheory.ToricRational.eq_one_of_chars
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:03:12.55333+00:00
-- url     : https://prove2.me/theorems/c8eb4269-8b43-5677-81df-0f94515274e1
-- title:
--   Toric Rational: eq one of chars
-- statement:
--   The Toric Rational construction uses the eq one of chars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValApplySubLtOne.lean#L241-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValApplySubLtOne.lean#L241-L246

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

theorem GlobalTheory.ToricRational.eq_one_of_chars {Δ Ω : Type} [CommGroup Δ] [Finite Δ] [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {a : Δ}
    (h : ∀ r : Δ →* Ωˣ, r a = 1) : a = 1 := by sorry
