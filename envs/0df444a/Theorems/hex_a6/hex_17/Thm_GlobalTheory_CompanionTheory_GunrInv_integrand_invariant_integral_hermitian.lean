-- Prove2me | Theorems.hex_a6.hex_17.Thm_GlobalTheory_CompanionTheory_GunrInv_integrand_invariant_integral_hermitian
-- name    : GlobalTheory.CompanionTheory.GunrInv.integrand_invariant_integral_hermitian
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:12:32.689307+00:00
-- url     : https://prove2.me/theorems/a61756bb-5b71-56f6-8c6c-866d7c93bd25
-- title:
--   Gunr Inv: integrand invariant integral hermitian
-- statement:
--   The Gunr Inv construction uses the integrand invariant integral hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralHermitianInvariance.lean#L108-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralHermitianInvariance.lean#L108-L115

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_2d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralHermitianInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrInv
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen
  PositivityTheory.SiegelWeilFormula.Gunr Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.GunrInv.integrand_invariant_integral_hermitian : HermitianLatticeInvariance := by sorry
