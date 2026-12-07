-- Prove2me | Theorems.hex_cf.hex_3d.Thm_GlobalTheory_CompanionTheory_WinertRn_rW_shift
-- name    : GlobalTheory.CompanionTheory.WinertRn.rW_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:57:57.295594+00:00
-- url     : https://prove2.me/theorems/cf3d5523-aa42-5957-b28e-415fd19c2311
-- title:
--   Winert Rn: r W shift
-- statement:
--   The Winert Rn construction uses the r W shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerRightUnipotentFormula.lean#L36-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerRightUnipotentFormula.lean#L36-L72

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_35.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerRightUnipotentFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WinertRn
variable {F : Type} [Field F]

theorem GlobalTheory.CompanionTheory.WinertRn.rW_shift {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    {E : Type} [Field E] [TopologicalSpace E] [MeasurableSpace E] [Algebra F E]
    (hE : Module.finrank F E = 2) (χ : AddChar F Circle) (σ : E ≃ₐ[F] E) (μ : Measure E) (lam : ℂ)
    (Φ : E → ℂ) (x A B C D Δ : F) (hΔ : Δ ≠ 0) (t : E) (ht : Algebra.norm F t = Δ) :
    GL2LocalData.rW χ σ μ lam (A / Δ) (A * x + B) (C / Δ) (C * x + D) (fun y => Φ (y * t)) 1 =
      GL2LocalData.rW χ σ μ lam (A / Δ) B (C / Δ) D
        (fun y => (χ (x * Algebra.norm F (y * t)) : ℂ) * Φ (y * t)) 1 := by sorry
