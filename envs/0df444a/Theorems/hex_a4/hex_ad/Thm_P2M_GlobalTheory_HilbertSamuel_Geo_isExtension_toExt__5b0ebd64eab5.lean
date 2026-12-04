-- Prove2me | Theorems.hex_a4.hex_ad.Thm_P2M_GlobalTheory_HilbertSamuel_Geo_isExtension_toExt__5b0ebd64eab5
-- name    : P2M_GlobalTheory_HilbertSamuel_Geo_isExtension_toExt__5b0ebd64eab5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:41:36.860142+00:00
-- url     : https://prove2.me/theorems/a4ad45ee-20d4-5995-bb62-b4c41d8360fd
-- title:
--   P2 M Global Theory Hilbert Samuel Geo is Extension to Ext  5b0ebd64eab5: P2 M Global Theory Hilbert Samuel Geo is Extension to Ext  5b0ebd64eab5
-- statement:
--   The P2 M Global Theory Hilbert Samuel Geo is Extension to Ext  5b0ebd64eab5 construction uses the P2 M Global Theory Hilbert Samuel Geo is Extension to Ext  5b0ebd64eab5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtBaseChange.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtBaseChange.lean#L104-L107

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeAlgebraMap
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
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

theorem P2M_GlobalTheory_HilbertSamuel_Geo_isExtension_toExt__5b0ebd64eab5 (j : ℕ) : IsExtension (G.toExt₂ E j) := by sorry

alias «GlobalTheory».«HilbertSamuel».«Geo».«isExtension_toExt₂» := P2M_GlobalTheory_HilbertSamuel_Geo_isExtension_toExt__5b0ebd64eab5
