-- Prove2me | Theorems.hex_70.hex_f0.Thm_GlobalTheory_CompanionTheory_GE_Dich_irreducibleSpace_subscheme
-- name    : GlobalTheory.CompanionTheory.GE.Dich.irreducibleSpace_subscheme
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:34:03.252365+00:00
-- url     : https://prove2.me/theorems/70f0dfec-4f1a-595d-9ec9-0b8c6160348a
-- title:
--   Dich: irreducible Space subscheme
-- statement:
--   The Dich construction uses the irreducible Space subscheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherianIdealIntegralOrSplit.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherianIdealIntegralOrSplit.lean#L20-L27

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

theorem GlobalTheory.CompanionTheory.GE.Dich.irreducibleSpace_subscheme {X : Scheme.{0}} (J : X.IdealSheafData)
    (h : IsIrreducible (J.support : Set X)) : IrreducibleSpace J.subscheme := by sorry
