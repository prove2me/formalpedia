-- Prove2me | Theorems.hex_b7.hex_0d.Thm_GlobalTheory_HilbertSamuel_Geo_toExt_mulE
-- name    : GlobalTheory.HilbertSamuel.Geo.toExt_mulE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:15:05.290195+00:00
-- url     : https://prove2.me/theorems/b70daec0-cb9b-556d-988d-808a5ec78faa
-- title:
--   Geo: to Ext mul E
-- statement:
--   The Geo construction uses the to Ext mul E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtBaseChange.lean#L109-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtBaseChange.lean#L109-L118

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeAlgebraMap
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open GlobalTheory GlobalTheory.HilbertSamuel
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.HilbertSamuel.Geo
variable (G : Geo F) (E : Type) [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HilbertSamuel.Geo.toExt_mulE (j : ℕ) (f : H0 G.str (G.adj₂ j) ⊤) :
    G.toExt E j (G.mulE j f) = (G.baseChange E).mulE j (G.toExt₂ E j f) := by sorry
