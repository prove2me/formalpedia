-- Prove2me | Theorems.hex_d9.hex_dc.Thm_GlobalTheory_CompanionTheory_Jp_Unif_finite_quot_sq
-- name    : GlobalTheory.CompanionTheory.Jp.Unif.finite_quot_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:54:32.163135+00:00
-- url     : https://prove2.me/theorems/d9dc79ff-914d-55ea-be97-7046c0048e4c
-- title:
--   Unif: finite quot sq
-- statement:
--   The Unif construction uses the finite quot sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformBoundednessStatement.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformBoundednessStatement.lean#L78-L84

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_22.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundednessStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Unif

theorem GlobalTheory.CompanionTheory.Jp.Unif.finite_quot_sq {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype (IsLocalRing.ResidueField O)] {ϖ : O} (hϖ : Irreducible ϖ) : Finite (O ⧸ Ideal.span {ϖ ^ 2}) := by sorry
