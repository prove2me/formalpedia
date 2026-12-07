-- Prove2me | Theorems.hex_6d.hex_5e.Thm_GlobalTheory_CompanionTheory_GaussLam_Right_continuous_kern
-- name    : GlobalTheory.CompanionTheory.GaussLam.Right.continuous_kern
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:28:15.908863+00:00
-- url     : https://prove2.me/theorems/6d5ea5fe-5845-5d83-8b7e-6b07a66ceea2
-- title:
--   Right: continuous kern
-- statement:
--   The Right construction uses the continuous kern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantNormOne.lean#L93-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantNormOne.lean#L93-L127

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_23.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
open Topology Filter
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.Right
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]

theorem GlobalTheory.CompanionTheory.GaussLam.Right.continuous_kern {χ : AddChar F Circle} (hχ : Continuous χ) {η : Fˣ →* ℂˣ}
    (hηc : Continuous η) (hη : ∀ a : Fˣ, ((η a : ℂˣ) : ℂ) = nsg E (a : F)) {Φ : E → ℂ}
    (hΦ : Continuous Φ) {g : F → ℂ} (hg : IsLocallyConstant g) (hg0 : g 0 = 0) :
    Continuous (kern E χ g Φ) := by sorry
