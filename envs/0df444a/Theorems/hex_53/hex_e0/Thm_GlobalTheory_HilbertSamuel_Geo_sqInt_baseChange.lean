-- Prove2me | Theorems.hex_53.hex_e0.Thm_GlobalTheory_HilbertSamuel_Geo_sqInt_baseChange
-- name    : GlobalTheory.HilbertSamuel.Geo.sqInt_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:47:16.188358+00:00
-- url     : https://prove2.me/theorems/53e0159e-4e84-566c-a61d-2966c16b51d1
-- title:
--   Geo: sq Int base Change
-- statement:
--   The Geo construction uses the sq Int base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoordsBaseChange.lean#L181-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoordsBaseChange.lean#L181-L203

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordsBaseChange
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField Set MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing GlobalTheory.TopForm GlobalTheory.ChartGlue
open GlobalTheory
variable {F : Type} [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.HilbertSamuel

theorem GlobalTheory.HilbertSamuel.Geo.sqInt_baseChange (G : Geo F) (j : ℕ) (τ : E →+* ℂ) {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (f : ι → H0 G.str (G.adj₂ j) ⊤) :
    (G.baseChange E).sqInt j τ (∑ i, c i • cval τ (G.toExt₂ E j (f i))) =
      G.sqInt j (τ.comp (algebraMap F E)) (∑ i, c i • cval (τ.comp (algebraMap F E)) (f i)) := by sorry
