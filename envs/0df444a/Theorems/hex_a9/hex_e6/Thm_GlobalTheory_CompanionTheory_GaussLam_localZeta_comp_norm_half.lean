-- Prove2me | Theorems.hex_a9.hex_e6.Thm_GlobalTheory_CompanionTheory_GaussLam_localZeta_comp_norm_half
-- name    : GlobalTheory.CompanionTheory.GaussLam.localZeta_comp_norm_half
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:27:27.444173+00:00
-- url     : https://prove2.me/theorems/a9e656a4-702a-50d1-89b6-1121336f8457
-- title:
--   Gauss Lam: local Zeta comp norm half
-- statement:
--   The Gauss Lam construction uses the local Zeta comp norm half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormGroupIndexTwo.lean#L10-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormGroupIndexTwo.lean#L10-L67

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_68.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormGroupIndexTwo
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam

theorem GlobalTheory.CompanionTheory.GaussLam.localZeta_comp_norm_half (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E]
    [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (η : Fˣ →* ℂˣ) (hc : Continuous η)
    (hη : ∀ a : Fˣ, ((η a : ℂˣ) : ℂ) = nsg E (a : F)) (κ : ℝ) (hκ : FibProp F E κ) (f : F → ℂ)
    (hf : f ∈ schwartzBruhat F) :
    localZeta (fun x : E => f (Algebra.norm F x)) 1 (1 / 2) =
      (κ / 2 : ℂ) * (localZeta f 1 (1 / 2) + localZeta f η (1 / 2)) := by sorry
