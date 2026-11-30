-- Prove2me | Theorems.hex_da.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_Chg_GenFib_relfinrank_block
-- name    : GlobalTheory.CompanionTheory.Ar.Chg.GenFib.relfinrank_block
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:25:34.881412+00:00
-- url     : https://prove2.me/theorems/da2a8618-b454-548a-91e1-2f12da302d92
-- title:
--   Gen Fib: relfinrank block
-- statement:
--   The Gen Fib construction uses the relfinrank block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyReindexed.lean#L222-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyReindexed.lean#L222-L228

import Mathlib
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_c9.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGenFibreChartDeg
import Definitions.hex_33.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartScalingIndep
import Definitions.hex_f8.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PAdjoinIndepRelfinrank
import Definitions.hex_2c.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowOfMemCellSec
import Definitions.hex_ad.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyReindexed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Chg GlobalTheory.CompanionTheory.Ar.Chg.GenFib
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
variable {K₀ : Type} {J₀ : K₀ → Type} {K : Type} {J : K → Type} {Ω₀ Ω : Type} [Field Ω₀] [Field Ω]
  [CharZero Ω₀] [CharZero Ω]

theorem GlobalTheory.CompanionTheory.Ar.Chg.GenFib.relfinrank_block (y₀ : (Σ k, J₀ k) → Ω₀) (y : (Σ k, J k) → Ω) (bk : K₀ → K)
    (v : (Σ k, J₀ k) → Σ k, J k) (hv : ∀ p, (v p).1 = bk p.1) (i : Ω₀ →+* Ω)
    (hy : ∀ p, y (v p) = i (y₀ p)) (h₀ : blockFnField y₀ = ⊤) (h : blockFnField y = ⊤) :
    IntermediateField.relfinrank (blockFnField (xPt y ∘ v)) (blockFnField (xPt y)) =
      (letI := i.toAlgebra; Module.finrank Ω₀ Ω) := by sorry
