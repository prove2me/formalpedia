-- Prove2me | Theorems.hex_7f.hex_d9.Thm_GlobalTheory_PeriodSpan_TorusExp_mem_closure_oneParam
-- name    : GlobalTheory.PeriodSpan.TorusExp.mem_closure_oneParam
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:38:09.557275+00:00
-- url     : https://prove2.me/theorems/7fd96e48-0f73-5ca5-b6d1-6218d26e3eff
-- title:
--   Torus Exp: mem closure one Param
-- statement:
--   The Torus Exp construction uses the mem closure one Param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorusPointsSubsetHolPeriodicOneParamSpan.lean#L159-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorusPointsSubsetHolPeriodicOneParamSpan.lean#L159-L175

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_45.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPerHolOne
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_9b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AnalyticDictionaryIsPointPeriodOrigin
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Definitions.hex_e6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorusPointsSubsetHolPeriodicOneParamSpan
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi
  ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory GlobalTheory.PeriodSpan GlobalTheory.PeriodSpan.TorusExp
variable {Λ : Type} [AddCommGroup Λ]

theorem GlobalTheory.PeriodSpan.TorusExp.mem_closure_oneParam [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (t : Over.mk (𝟙 (Sp ℂ)) ⟶ splitTorus (Spec (.of ℂ)) Λ) :
    t ∈ Subgroup.closure (⋃ n : Λ →+ ℤ, Set.range (oneParam n)) := by sorry
