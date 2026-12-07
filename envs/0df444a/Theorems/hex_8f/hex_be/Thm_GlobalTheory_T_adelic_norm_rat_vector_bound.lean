-- Prove2me | Theorems.hex_8f.hex_be.Thm_GlobalTheory_T_adelic_norm_rat_vector_bound
-- name    : GlobalTheory.T.adelic_norm_rat_vector_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:55.01764+00:00
-- url     : https://prove2.me/theorems/8fbe3ded-08b1-5a83-88f7-18d50bfc9258
-- title:
--   T: adelic norm rat vector bound
-- statement:
--   The T construction uses the adelic norm rat vector bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicNormRatVectorBoundStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicNormRatVectorBoundStatement.lean#L10-L11

import Mathlib
import Definitions.hex_f9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicNormRatVectorBound
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_f6.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicNormRatVectorBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open scoped NumberField.AdeleRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelic_norm_rat_vector_bound : ∀ M : ℕ, 0 < M → ∀ z : Fin 3 → ℚ, (∀ i, ∃ k : ℤ, (M : ℚ) * z i = k) → Reduction.adelicNorm (Reduction.ratVec z : Fin 3 → 𝔸[ℚ]) ≤ M * ∑ i, |((z i : ℚ) : ℝ)| := by sorry
