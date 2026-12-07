-- Prove2me | Theorems.hex_d2.hex_3b.Thm_P2M_GlobalTheory_HSCore_RatPt_c__pos_9502a7eb51d9
-- name    : P2M_GlobalTheory_HSCore_RatPt_c__pos_9502a7eb51d9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:54:19.914771+00:00
-- url     : https://prove2.me/theorems/d23b1d10-dc07-535c-a92a-d38bc9d17bf1
-- title:
--   P2 M Global Theory HSCore Rat Pt c  pos 9502a7eb51d9: P2 M Global Theory HSCore Rat Pt c  pos 9502a7eb51d9
-- statement:
--   The P2 M Global Theory HSCore Rat Pt c  pos 9502a7eb51d9 construction uses the P2 M Global Theory HSCore Rat Pt c  pos 9502a7eb51d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsCoordAtPoints.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsCoordAtPoints.lean#L54-L55

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_3b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecHeightSmulAlgebraMap
import Definitions.hex_aa.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinrankLineBundleSectionsFiniteEtale
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
import Definitions.hex_51.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoordAtPoints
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
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory GlobalTheory.HSCore
variable {K : Type} [Field K] [NumberField K]
open GlobalTheory.HSCore.RatPt
variable {G : Geo K} {s : Fin G.D → Fin G.N → K} (x : RatPt G s)

theorem P2M_GlobalTheory_HSCore_RatPt_c__pos_9502a7eb51d9 (τ : K →+* ℂ) : 0 < x.c₂ τ := by sorry

alias «GlobalTheory».«HSCore».«RatPt».«c₂_pos» := P2M_GlobalTheory_HSCore_RatPt_c__pos_9502a7eb51d9
