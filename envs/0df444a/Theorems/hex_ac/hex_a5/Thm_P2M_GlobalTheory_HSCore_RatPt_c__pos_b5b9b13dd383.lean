-- Prove2me | Theorems.hex_ac.hex_a5.Thm_P2M_GlobalTheory_HSCore_RatPt_c__pos_b5b9b13dd383
-- name    : P2M_GlobalTheory_HSCore_RatPt_c__pos_b5b9b13dd383
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:53:17.885829+00:00
-- url     : https://prove2.me/theorems/aca5627b-bcfd-5278-a1b3-5db7db142c70
-- title:
--   P2 M Global Theory HSCore Rat Pt c  pos b5b9b13dd383: P2 M Global Theory HSCore Rat Pt c  pos b5b9b13dd383
-- statement:
--   The P2 M Global Theory HSCore Rat Pt c  pos b5b9b13dd383 construction uses the P2 M Global Theory HSCore Rat Pt c  pos b5b9b13dd383 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsCoordAtPoints.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsCoordAtPoints.lean#L51-L52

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

theorem P2M_GlobalTheory_HSCore_RatPt_c__pos_b5b9b13dd383 (τ : K →+* ℂ) : 0 < x.c₁ τ := by sorry

alias «GlobalTheory».«HSCore».«RatPt».«c₁_pos» := P2M_GlobalTheory_HSCore_RatPt_c__pos_b5b9b13dd383
