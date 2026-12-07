-- Prove2me | Theorems.hex_87.hex_56.Thm_GlobalTheory_T_compact_columns_norm_lower_bound
-- name    : GlobalTheory.T.compact_columns_norm_lower_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:31.93198+00:00
-- url     : https://prove2.me/theorems/87569f96-499e-528f-b50c-2583af633710
-- title:
--   T: compact columns norm lower bound
-- statement:
--   The T construction uses the compact columns norm lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactColumnsNormLowerBoundStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactColumnsNormLowerBoundStatement.lean#L10-L11

import Mathlib
import Definitions.hex_38.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactColumnsNormLowerBound
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_ba.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactColumnsNormLowerBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compact_columns_norm_lower_bound : ∀ (K : Type) [Field K] [NumberField K] (C : Set (AdelicGLn.AdelicGL K 3)), IsCompact C → ∃ ε : ℝ, 0 < ε ∧ ∀ m ∈ C, ∀ j : Fin 3, Reduction.HasFiniteContent (fun i => (m : Matrix (Fin 3) (Fin 3) 𝔸[K]) i j) ∧ ε ≤ Reduction.adelicNorm (fun i => (m : Matrix (Fin 3) (Fin 3) 𝔸[K]) i j) := by sorry
