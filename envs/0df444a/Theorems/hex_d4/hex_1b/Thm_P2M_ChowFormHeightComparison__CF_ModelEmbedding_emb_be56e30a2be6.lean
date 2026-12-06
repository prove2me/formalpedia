-- Prove2me | Theorems.hex_d4.hex_1b.Thm_P2M_ChowFormHeightComparison__CF_ModelEmbedding_emb_be56e30a2be6
-- name    : P2M_ChowFormHeightComparison__CF_ModelEmbedding_emb_be56e30a2be6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:45:58.130083+00:00
-- url     : https://prove2.me/theorems/d41b2eb4-cd2a-55dd-bd43-f3457d258e23
-- title:
--   P2 M Chow Form Height Comparison  CF Model Embedding emb be56e30a2be6: P2 M Chow Form Height Comparison  CF Model Embedding emb be56e30a2be6
-- statement:
--   The P2 M Chow Form Height Comparison  CF Model Embedding emb be56e30a2be6 construction uses the P2 M Chow Form Height Comparison  CF Model Embedding emb be56e30a2be6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DescEval.lean#L22-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DescEval.lean#L22-L64

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_c2.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFUnitNeZero
import Definitions.hex_c5.hex_5b.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_DescEval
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

theorem P2M_ChowFormHeightComparison__CF_ModelEmbedding_emb_be56e30a2be6 (hM : M.IsCl t) (hH : H.IsLB) (hd : M.GenTriv H d) (hv : ∀ j, M.HasVal d (σ j) (t j))
    (hs : ⨆ k, nonzeroLocus (σ k) = ⊤) : Emb M.s σ := by sorry

alias «ChowFormHeightComparison₂».«CF».«ModelEmbedding».«emb» := P2M_ChowFormHeightComparison__CF_ModelEmbedding_emb_be56e30a2be6
