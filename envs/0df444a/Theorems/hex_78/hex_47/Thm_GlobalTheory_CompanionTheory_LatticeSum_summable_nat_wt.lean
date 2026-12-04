-- Prove2me | Theorems.hex_78.hex_47.Thm_GlobalTheory_CompanionTheory_LatticeSum_summable_nat_wt
-- name    : GlobalTheory.CompanionTheory.LatticeSum.summable_nat_wt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:02:22.43791+00:00
-- url     : https://prove2.me/theorems/7847154d-6eba-55ba-978b-65fe898ac75d
-- title:
--   Lattice Sum: summable nat wt
-- statement:
--   The Lattice Sum construction uses the summable nat wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TsumProdEqPow.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TsumProdEqPow.lean#L20-L24

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_db.hex_b4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailExtra
import Definitions.hex_5f.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumProdEqPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeSum

theorem GlobalTheory.CompanionTheory.LatticeSum.summable_nat_wt : Summable fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹ := by sorry
