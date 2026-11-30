-- Prove2me | Theorems.hex_50.hex_d6.Thm_GlobalTheory_GenericSpecial_ext_unit_ne
-- name    : GlobalTheory.GenericSpecial.ext_unit_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:23:19.441153+00:00
-- url     : https://prove2.me/theorems/50d62abd-b8a7-5a12-91ed-8f39d9a2c895
-- title:
--   Generic Special: ext unit ne
-- statement:
--   The Generic Special construction uses the ext unit ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SpecialiseGenericSolutionAlmostAllPoints.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SpecialiseGenericSolutionAlmostAllPoints.lean#L11-L18

import Mathlib
import Definitions.hex_d0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DedekindFiniteTypeIdealCodimensionStatement
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroForallPointExtendSubalgebraStatement
import Definitions.hex_f6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsMemSubalgebraOfFiniteTypeAlgebraStatement
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemMaximalPowOfJetsVanishStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialiseGenericSolutionAlmostAllPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.GenericSpecial

theorem GlobalTheory.GenericSpecial.ext_unit_ne {k R : Type} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    (S : Subalgebra k R) (L : R →ₗ[k] k) (hone : L 1 = 1)
    (hmul : ∀ x ∈ S, ∀ z ∈ S, L (x * z) = L x * L z) (x : R) (hx : x ∈ S) (hu : IsUnit x)
    (hi : Ring.inverse x ∈ S) : L x ≠ 0 := by sorry
