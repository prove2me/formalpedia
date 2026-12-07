-- Prove2me | Theorems.hex_ba.hex_a3.Thm_GlobalTheory_CompanionTheory_ConverseGL3NF_vecCoeff_one_eq_zero
-- name    : GlobalTheory.CompanionTheory.ConverseGL3NF.vecCoeff_one_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:40.326503+00:00
-- url     : https://prove2.me/theorems/baa306c3-2363-50c9-9452-b640697f7339
-- title:
--   Converse GL3 NF: vec Coeff one eq zero
-- statement:
--   The Converse GL3 NF construction uses the vec Coeff one eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L16-L38

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_eb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl3ConstantTermUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3NF
variable {K : Type} [Field K] [NumberField K]
local notation "A" => algebraMap K 𝔸[K]

theorem GlobalTheory.CompanionTheory.ConverseGL3NF.vecCoeff_one_eq_zero {ι : Type*} [Fintype ι] {ξ : ι → K} (h : ξ ≠ 0) :
    vecCoeff (fun _ : ι → 𝔸[K] => (1 : ℂ)) ξ = 0 := by sorry
