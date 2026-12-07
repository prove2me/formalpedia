-- Prove2me | Theorems.hex_bd.hex_bd.Thm_GlobalTheory_CompanionTheory_ConverseGL3NF_setIntegral_tsum_eq_zero
-- name    : GlobalTheory.CompanionTheory.ConverseGL3NF.setIntegral_tsum_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:22.388262+00:00
-- url     : https://prove2.me/theorems/bdbdd946-cb42-58b3-ad4e-da4236e33891
-- title:
--   Converse GL3 NF: set Integral tsum eq zero
-- statement:
--   The Converse GL3 NF construction uses the set Integral tsum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L59-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L59-L79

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

theorem GlobalTheory.CompanionTheory.ConverseGL3NF.setIntegral_tsum_eq_zero {ι : Type*} [Fintype ι] {F : NQ K → (ι → 𝔸[K]) → ℂ}
    (hc : ∀ q, Continuous (F q)) {b : NQ K → ℝ} (hb : Summable b)
    (hbd : ∀ q y, y ∈ vecDomain K ι → ‖F q y‖ ≤ b q)
    (h0 : ∀ q, ∫ y in vecDomain K ι, F q y ∂vecMeasure K ι = 0) :
    ∫ y in vecDomain K ι, ∑' q, F q y ∂vecMeasure K ι = 0 := by sorry
