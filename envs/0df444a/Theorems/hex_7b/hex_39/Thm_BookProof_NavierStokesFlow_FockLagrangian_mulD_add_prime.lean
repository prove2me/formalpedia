-- Prove2me | Theorems.hex_7b.hex_39.Thm_BookProof_NavierStokesFlow_FockLagrangian_mulD_add_prime
-- name    : BookProof.NavierStokesFlow.FockLagrangian.mulD_add_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-18T11:38:55.568464+00:00
-- url     : https://prove2.me/theorems/7b394125-9d49-4951-a539-98aee4f04de3
-- title:
--   BookProof.NavierStokesFlow.FockLagrangian.mulD_add'
-- statement:
--   BookProof.NavierStokesFlow.FockLagrangian.mulD_add'

-- Generated from ChapterNavierStokesFockLagrangian.lean — theorem BookProof.NavierStokesFlow.FockLagrangian.mulD_add'
import Mathlib
import Definitions.hex_dd.hex_a3.Def_ChapterNavierStokesFockLagrangian
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.SirkFinitePrecision
open BookProof.SirkFinitePrecision.CertInterval
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockLagrangian


open MeasureTheory



open FullEsa FockContinuum

variable {X : Type*} [MeasurableSpace X]

theorem BookProof.NavierStokesFlow.FockLagrangian.mulD_add_prime (μ : Measure X) {g h₁ h₂ h : X → ℝ} (hh₁ : Measurable h₁)
    (hh₂ : Measurable h₂) (hh : Measurable h) (d₁ : DominatedOn μ g h₁)
    (d₂ : DominatedOn μ g h₂) (d : DominatedOn μ g h) (heq : ∀ x, h x = h₁ x + h₂ x) :
    mulD μ hh₁ d₁ + mulD μ hh₂ d₂ = mulD μ hh d := by sorry
