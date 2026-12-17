-- Prove2me | Theorems.hex_9d.hex_d8.Thm_GlobalTheory_SelfCont_tendsto_zero_of_pow
-- name    : GlobalTheory.SelfCont.tendsto_zero_of_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:17:55.512588+00:00
-- url     : https://prove2.me/theorems/9dd804dc-c153-5bfb-89f2-c9259b205a7c
-- title:
--   Self Cont: tendsto zero of pow
-- statement:
--   The Self Cont construction uses the tendsto zero of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionContinuousLimit.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionContinuousLimit.lean#L21-L33

import Mathlib
import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_89.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartUniformBoundStatement
import Definitions.hex_47.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionContinuousLimit
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.HermLB GlobalTheory.CxPts GlobalTheory.MetFam GlobalTheory.Published
open GlobalTheory GlobalTheory.SelfCont

theorem GlobalTheory.SelfCont.tendsto_zero_of_pow {ι α : Type} [Fintype ι] {l : Filter α} (d : ℕ) (Φ : α → MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (h : ∀ n : ι → ℤ, Tendsto (fun R => Φ R (lin (fun i => (n i : ℝ)) ^ d)) l (𝓝 0))
    (h' : ∀ (P : MvPolynomial ι ℝ) (e : ℕ), e ≠ d → P.IsHomogeneous e → ∀ R, Φ R P = 0) (P : MvPolynomial ι ℝ) :
    Tendsto (fun R => Φ R P) l (𝓝 0) := by sorry
