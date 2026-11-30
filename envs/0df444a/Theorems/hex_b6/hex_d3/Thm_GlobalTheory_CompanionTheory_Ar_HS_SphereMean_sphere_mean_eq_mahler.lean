-- Prove2me | Theorems.hex_b6.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_sphere_mean_eq_mahler
-- name    : GlobalTheory.CompanionTheory.Ar.HS.SphereMean.sphere_mean_eq_mahler
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:19:59.242531+00:00
-- url     : https://prove2.me/theorems/b6d3fc79-44aa-5ced-9537-4497e4b9ebd2
-- title:
--   Sphere Mean: sphere mean eq mahler
-- statement:
--   The Sphere Mean construction uses the sphere mean eq mahler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanEqMahler.lean#L169-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanEqMahler.lean#L169-L252

import Mathlib
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_fb.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.HS NumberField MeasureTheory Matrix GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HS GlobalTheory.CompanionTheory.Ar.HS.SphereMean
open Metric Set
open scoped ENNReal Pointwise

theorem GlobalTheory.CompanionTheory.Ar.HS.SphereMean.sphere_mean_eq_mahler : ∀ (N k : ℕ) (h : HermNorm N) (B : Matrix (Fin N) (Fin N) ℂ)
    (f : MvPolynomial (Fin k × Fin N) ℂ), 1 ≤ N → f ≠ 0 → (h.mat * B)ᴴ * (h.mat * B) = 1 →
    ∫ t : Fin k → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
      Real.log ‖MvPolynomial.eval (fun p : Fin k × Fin N =>
        (B *ᵥ fun a => (t p.1 : EuclideanSpace ℂ (Fin N)) a) p.2) f‖
      ∂(Measure.pi fun _ => Tuple.sphP N) = mahler h k f := by sorry
