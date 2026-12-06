-- Prove2me | Theorems.hex_c0.hex_14.Thm_P2M_ChowFormHeightComparison__CF_ModelEmbedding_desc_eval_44de2222f1e1
-- name    : P2M_ChowFormHeightComparison__CF_ModelEmbedding_desc_eval_44de2222f1e1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:12:21.910701+00:00
-- url     : https://prove2.me/theorems/c014fbe3-ec3a-522f-b5ff-f5770dfbda41
-- title:
--   P2 M Chow Form Height Comparison  CF Model Embedding desc eval 44de2222f1e1: P2 M Chow Form Height Comparison  CF Model Embedding desc eval 44de2222f1e1
-- statement:
--   The P2 M Chow Form Height Comparison  CF Model Embedding desc eval 44de2222f1e1 construction uses the P2 M Chow Form Height Comparison  CF Model Embedding desc eval 44de2222f1e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DescEval.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DescEval.lean#L66-L70

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_c2.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFUnitNeZero
import Definitions.hex_c5.hex_5b.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_DescEval
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.ZH GlobalTheory.ZH.RatModel GlobalTheory.Points
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
open ChowFormHeightComparison₂.CF.ModelEmbedding
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {H : LB M.Z} {d : H.ι → Ω} {m : ℕ}
  {σ : Fin m → H.Sec} {t : Fin m → Ω}

theorem P2M_ChowFormHeightComparison__CF_ModelEmbedding_desc_eval_44de2222f1e1 (U : M.Z.Opens) (hV : M.pt (IsLocalRing.closedPoint Ω) ∈ U) (f : Γ(M.Z, U)) :
    (Scheme.descResidueField (Scheme.stalkClosedPointTo (R := CommRingCat.of Ω) M.pt)).hom
      ((M.Z.evaluation U _ hV).hom f) = valF M.pt U f := by sorry

alias «ChowFormHeightComparison₂».«CF».«ModelEmbedding».«desc_eval» := P2M_ChowFormHeightComparison__CF_ModelEmbedding_desc_eval_44de2222f1e1
