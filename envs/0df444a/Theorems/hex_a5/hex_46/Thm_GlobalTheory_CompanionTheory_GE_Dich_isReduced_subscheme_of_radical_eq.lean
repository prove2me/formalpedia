-- Prove2me | Theorems.hex_a5.hex_46.Thm_GlobalTheory_CompanionTheory_GE_Dich_isReduced_subscheme_of_radical_eq
-- name    : GlobalTheory.CompanionTheory.GE.Dich.isReduced_subscheme_of_radical_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:33:55.778109+00:00
-- url     : https://prove2.me/theorems/a54612c5-e15c-5a55-94e2-39047ed2b69f
-- title:
--   Dich: is Reduced subscheme of radical eq
-- statement:
--   The Dich construction uses the is Reduced subscheme of radical eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherianIdealIntegralOrSplit.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherianIdealIntegralOrSplit.lean#L11-L18

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherianIdealIntegralOrSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Dich
open TopologicalSpace Scheme.IdealSheafData

theorem GlobalTheory.CompanionTheory.GE.Dich.isReduced_subscheme_of_radical_eq {X : Scheme.{0}} (J : X.IdealSheafData)
    (h : J.radical = J) : IsReduced J.subscheme := by sorry
