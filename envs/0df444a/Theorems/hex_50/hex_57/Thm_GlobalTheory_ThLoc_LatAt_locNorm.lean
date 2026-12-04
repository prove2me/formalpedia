-- Prove2me | Theorems.hex_50.hex_57.Thm_GlobalTheory_ThLoc_LatAt_locNorm
-- name    : GlobalTheory.ThLoc.LatAt.locNorm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:19:26.012014+00:00
-- url     : https://prove2.me/theorems/5057c7fb-041a-5efd-8f01-63d9d4888f60
-- title:
--   Lat At: loc Norm
-- statement:
--   The Lat At construction uses the loc Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ThetaZJetsThree.lean#L64-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ThetaZJetsThree.lean#L64-L64

import Mathlib
import Definitions.hex_42.hex_c6.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementH
import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.Th1.H (cmL CmOK matH IsSelfDual Th alphaQ)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.Th1.E (IntCurve Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open GlobalTheory GlobalTheory.ThLoc
open GlobalTheory.ThLoc.LatAt
variable {a₀ : ℕ} {b₀ c₀ : ℤ} {dK : ℕ} {ha : 0 < a₀} {hdK : 0 < dK} {lam : ℂ} {hlam : lam ≠ 0} {n : Type} [Fintype n]
  [DecidableEq n] {h : Matrix n n ℂ} {Λ : AddSubgroup (n → ℂ)} {θ : (n → ℂ) → ℂ} {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]}

theorem GlobalTheory.ThLoc.LatAt.locNorm (H : LatAt a₀ b₀ c₀ dK ha hdK lam hlam h Λ θ p ι) : LocNorm a₀ b₀ dK ha hdK lam hlam h Λ θ p ι := by sorry
