-- Prove2me | Theorems.hex_5d.hex_11.Thm_GlobalTheory_T_constant_fibre_rank_stalk_rank
-- name    : GlobalTheory.T.constant_fibre_rank_stalk_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:57:58.843989+00:00
-- url     : https://prove2.me/theorems/5d1126fc-ce81-5a32-ac56-78abd5e3abb8
-- title:
--   T: constant fibre rank stalk rank
-- statement:
--   The T construction uses the constant fibre rank stalk rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantFibreRankStalkRankStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantFibreRankStalkRankStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantFibreRankStalkRank
import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_3a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantFibreRankStalkRankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.constant_fibre_rank_stalk_rank : ∀ (R K : Type) [CommRing R] [AddCommGroup K] [Module R K] [Module.Finite R K] [Module.Projective R K] (g : ℕ), (∀ (k : Type) [Field k] [Algebra R k], Module.finrank k (k ⊗[R] K) = g) → ∀ p : PrimeSpectrum R, Module.rankAtStalk K p = g := by sorry
