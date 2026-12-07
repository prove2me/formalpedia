-- Prove2me | Theorems.hex_95.hex_77.Thm_GlobalTheory_CompanionTheory_ConverseGL3_vecCoeff_one_eq_zero
-- name    : GlobalTheory.CompanionTheory.ConverseGL3.vecCoeff_one_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:48.966054+00:00
-- url     : https://prove2.me/theorems/95774f70-a045-5708-ad82-a164ff66152d
-- title:
--   Converse GL3: vec Coeff one eq zero
-- statement:
--   The Converse GL3 construction uses the vec Coeff one eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L14-L36

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_bc.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConverseTheoremConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3
local notation "A" => algebraMap ℚ 𝔸[ℚ]

theorem GlobalTheory.CompanionTheory.ConverseGL3.vecCoeff_one_eq_zero {ι : Type*} [Fintype ι] {ξ : ι → ℚ} (h : ξ ≠ 0) :
    vecCoeff (fun _ : ι → 𝔸[ℚ] => (1 : ℂ)) ξ = 0 := by sorry
