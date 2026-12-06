-- Prove2me | Theorems.hex_9e.hex_0e.Thm_GlobalTheory_CompanionTheory_PolyDenominator_finite_zeros
-- name    : GlobalTheory.CompanionTheory.PolyDenominator.finite_zeros
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:17:06.960933+00:00
-- url     : https://prove2.me/theorems/9e0e4e29-1452-5a50-9688-3199b05d1466
-- title:
--   Poly Denominator: finite zeros
-- statement:
--   The Poly Denominator construction uses the finite zeros property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinGluing.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinGluing.lean#L14-L24

import Mathlib
import Definitions.hex_42.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_IwasawaUnipotent_IwaU
import Definitions.hex_73.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GaloisBoundFirst
import Definitions.hex_c0.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinGluing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set
open PositivityTheory.Rg.SwEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolyDenominator

theorem GlobalTheory.CompanionTheory.PolyDenominator.finite_zeros (B : ℂ → ℂ) (hB : Differentiable ℂ B) (hz : ∃ z, B z ≠ 0) {Q : Set ℂ} (hQ : IsCompact Q) :
    {z | z ∈ Q ∧ B z = 0}.Finite := by sorry
