-- Prove2me | Theorems.hex_d3.hex_a8.Thm_GlobalTheory_CompanionTheory_Jp_Unif_finite_quotient_level_square_congruence
-- name    : GlobalTheory.CompanionTheory.Jp.Unif.finite_quotient_level_square_congruence
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:59.750896+00:00
-- url     : https://prove2.me/theorems/d3a82718-fea8-54b6-87cb-1ef987375995
-- title:
--   Unif: finite quotient level square congruence
-- statement:
--   The Unif construction uses the finite quotient level square congruence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformBoundednessStatement.lean#L86-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformBoundednessStatement.lean#L86-L98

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

theorem GlobalTheory.CompanionTheory.Jp.Unif.finite_quotient_level_square_congruence {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype (IsLocalRing.ResidueField O)] (n : ℕ) {ϖ : O} (hϖ : Irreducible ϖ) :
    Finite (GL (Ix n) O ⧸ Gam2 (n := n) ϖ) := by sorry
