-- Prove2me | Theorems.hex_63.hex_19.Thm_GlobalTheory_CuspGeo_TrReal_mul_apply_dot
-- name    : GlobalTheory.CuspGeo.TrReal.mul_apply_dot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:30:47.744417+00:00
-- url     : https://prove2.me/theorems/63197399-0213-54e1-94b3-1a0f03f34fe1
-- title:
--   Tr Real: mul apply dot
-- statement:
--   The Tr Real construction uses the mul apply dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TraceFormRealCoordinatesIntegralGram.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TraceFormRealCoordinatesIntegralGram.lean#L51-L54

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_ea.hex_32.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogNormEstimates
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Definitions.hex_8a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceFormRealCoordinatesIntegralGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.TrReal
variable (I : AutInst)
variable {I} {N : ℕ} (ρ : (InfinitePlace I.F → Fin I.n → ℂ) ≃ₗ[ℝ] (Fin N → ℝ))

theorem GlobalTheory.CuspGeo.TrReal.mul_apply_dot (A X : Matrix (Fin N) (Fin N) ℝ) (i j) :
    (Aᵀ * X * A) i j = (fun k => A k i) ⬝ᵥ (X *ᵥ fun l => A l j) := by sorry
