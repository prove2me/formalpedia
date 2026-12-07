-- Prove2me | Theorems.hex_c3.hex_1e.Thm_GlobalTheory_T_norm_W_mul_eq_norm_W_dg_of_diag
-- name    : GlobalTheory.T.norm_W_mul_eq_norm_W_dg_of_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:56.37712+00:00
-- url     : https://prove2.me/theorems/c31efd83-bc96-5128-add3-3648b91d605a
-- title:
--   T: norm W mul eq norm W dg of diag
-- statement:
--   The T construction uses the norm W mul eq norm W dg of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNormDiagonalReductionAltBis.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNormDiagonalReductionAltBis.lean#L10-L11

import Mathlib
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWBorelMul
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_ad.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReductionAltBis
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

theorem GlobalTheory.T.norm_W_mul_eq_norm_W_dg_of_diag : ∀ (K : Type) [Field K] [NumberField K] (V : Submodule ℂ (Ad3.K.G3K K → ℂ)), Ad3.K.WhAK V → ∀ W ∈ V, ∀ β ∈ (Reduction.adelicBorel : Subgroup (Ad3.K.G3K K)), ∀ t1 t2 t3 : (𝔸[K])ˣ, (β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 0 0 = t1 → (β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 1 1 = t2 → (β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 2 2 = t3 → ∀ k : Ad3.K.G3K K, ‖W (β * k)‖ = ‖W (Ad3.dg (t1 * t2⁻¹ * (t2 * t3⁻¹)) (t2 * t3⁻¹) 1 * k)‖ := by sorry
