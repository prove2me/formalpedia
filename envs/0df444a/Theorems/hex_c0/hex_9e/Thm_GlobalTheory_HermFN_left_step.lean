-- Prove2me | Theorems.hex_c0.hex_9e.Thm_GlobalTheory_HermFN_left_step
-- name    : GlobalTheory.HermFN.left_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:39:50.092666+00:00
-- url     : https://prove2.me/theorems/c09e7472-c605-522b-93ea-69c7f52469ef
-- title:
--   Herm FN: left step
-- statement:
--   The Herm FN construction uses the left step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlTwoPosRatHermiteNormalFormMobius.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlTwoPosRatHermiteNormalFormMobius.lean#L40-L47

import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_f2.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatHermiteNormalFormMobius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.HermFN

theorem GlobalTheory.HermFN.left_step (m0 m1 A B C D : ℤ) (N : ℕ) (τ : ℂ) (hN : (N : ℂ) ≠ 0) (hD : (C : ℂ) * τ + D ≠ 0) :
    (m0 : ℂ) / N * (((A : ℂ) * τ + B) / ((C : ℂ) * τ + D)) + (m1 : ℂ) / N =
      (((m0 * A + m1 * C : ℤ) : ℂ) * τ + ((m0 * B + m1 * D : ℤ) : ℂ)) / (N * ((C : ℂ) * τ + D)) := by sorry
