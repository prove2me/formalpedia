-- Prove2me | Theorems.hex_61.hex_d4.Thm_P2M_GlobalTheory_HilbertSamuel_Geo_isConj__Tw_628ee2d6ea22
-- name    : P2M_GlobalTheory_HilbertSamuel_Geo_isConj__Tw_628ee2d6ea22
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:56:44.670743+00:00
-- url     : https://prove2.me/theorems/61d401bd-97aa-5ee0-a795-dbc44d394704
-- title:
--   P2 M Global Theory Hilbert Samuel Geo is Conj  Tw 628ee2d6ea22: P2 M Global Theory Hilbert Samuel Geo is Conj  Tw 628ee2d6ea22
-- statement:
--   The P2 M Global Theory Hilbert Samuel Geo is Conj  Tw 628ee2d6ea22 construction uses the P2 M Global Theory Hilbert Samuel Geo is Conj  Tw 628ee2d6ea22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryOfFrameNormConj.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryOfFrameNormConj.lean#L84-L85

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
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
open scoped ComplexConjugate
open GlobalTheory
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Geo
variable (G : Geo F)

theorem P2M_GlobalTheory_HilbertSamuel_Geo_isConj__Tw_628ee2d6ea22 (m : ℤ) (σ : F →+* ℂ) : (G.φTw m σ).IsConj (G.φTw m (ComplexEmbedding.conjugate σ)) := by sorry

alias «GlobalTheory».«HilbertSamuel».«Geo».«isConj_φTw» := P2M_GlobalTheory_HilbertSamuel_Geo_isConj__Tw_628ee2d6ea22
