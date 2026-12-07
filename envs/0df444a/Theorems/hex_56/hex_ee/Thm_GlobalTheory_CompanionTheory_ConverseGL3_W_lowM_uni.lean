-- Prove2me | Theorems.hex_56.hex_ee.Thm_GlobalTheory_CompanionTheory_ConverseGL3_W_lowM_uni
-- name    : GlobalTheory.CompanionTheory.ConverseGL3.W_lowM_uni
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:40.74647+00:00
-- url     : https://prove2.me/theorems/56ee8014-07ba-5678-b936-30efc5976e9f
-- title:
--   Converse GL3: W low M uni
-- statement:
--   The Converse GL3 construction uses the W low M uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L130-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L130-L136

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
attribute [local instance] GlobalTheory.CompanionTheory.ConverseGL3.countable_GL2

theorem GlobalTheory.CompanionTheory.ConverseGL3.W_lowM_uni {W : G3 → ℂ}
    (hpsi : ∀ x y z g, W (uni x y z * g) = (adelicChar ℚ (x + z) : ℂ) * W g)
    (γ : GL (Fin 2) ℚ) (c z : 𝔸[ℚ]) (g : G3) :
    W (dia (e1 γ) * (lowM c * uni 0 0 z * g)) =
      (adelicChar ℚ (A (γ.val 1 1) * z) : ℂ) * W (dia (e1 γ) * (lowM c * g)) := by sorry
