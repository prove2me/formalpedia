-- Prove2me | Theorems.hex_92.hex_bf.Thm_GlobalTheory_GenericSpecial_lin_eq_of_zero_iff
-- name    : GlobalTheory.GenericSpecial.lin_eq_of_zero_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:17:45.03013+00:00
-- url     : https://prove2.me/theorems/92bf42f8-1670-414a-a8c0-08ce39f02ace
-- title:
--   Generic Special: lin eq of zero iff
-- statement:
--   The Generic Special construction uses the lin eq of zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SpecialiseGenericSolutionAlmostAllPoints.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SpecialiseGenericSolutionAlmostAllPoints.lean#L20-L26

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

theorem GlobalTheory.GenericSpecial.lin_eq_of_zero_iff {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (g h : A →ₗ[k] k) (hg : g 1 = 1) (hh : h 1 = 1) (hk : ∀ u, g u = 0 ↔ h u = 0) (u : A) :
    g u = h u := by sorry
