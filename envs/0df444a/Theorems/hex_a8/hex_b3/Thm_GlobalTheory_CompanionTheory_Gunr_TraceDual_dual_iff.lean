-- Prove2me | Theorems.hex_a8.hex_b3.Thm_GlobalTheory_CompanionTheory_Gunr_TraceDual_dual_iff
-- name    : GlobalTheory.CompanionTheory.Gunr.TraceDual.dual_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:28:00.932499+00:00
-- url     : https://prove2.me/theorems/a8b3d571-26fb-5575-a88e-fe2dd0d80d87
-- title:
--   Trace Dual: dual iff
-- statement:
--   The Trace Dual construction uses the dual iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceDualAtPlace.lean#L52-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceDualAtPlace.lean#L52-L86

import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_d8.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDualAtPlace
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gunr GlobalTheory.CompanionTheory.Gunr.TraceDual
open NumberField IsDedekindDomain PositivityTheory.SiegelWeilFormula.Gunr HeckeCharacterZeroLocus.SiegelWeilU
open scoped TensorProduct
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {d : ℕ}

theorem GlobalTheory.CompanionTheory.Gunr.TraceDual.dual_iff (O : Subring K) (b : Module.Basis (Fin d) K A)
    (hc : ∀ i j k, b.repr (b i * b j) k ∈ O) (u : K) (huO : u ∈ O)
    (hu : u * (Algebra.traceMatrix K b).det = 1) (a : A) :
    (∀ y : A, (∀ k, b.repr y k ∈ O) → Algebra.trace K A (a * y) ∈ O) ↔ ∀ k, b.repr a k ∈ O := by sorry
