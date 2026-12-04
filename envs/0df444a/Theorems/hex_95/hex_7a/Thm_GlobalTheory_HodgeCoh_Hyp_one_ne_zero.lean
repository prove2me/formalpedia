-- Prove2me | Theorems.hex_95.hex_7a.Thm_GlobalTheory_HodgeCoh_Hyp_one_ne_zero
-- name    : GlobalTheory.HodgeCoh.Hyp.one_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:06:20.289961+00:00
-- url     : https://prove2.me/theorems/957aa65d-119d-5d9e-ae68-f03a484ceabc
-- title:
--   Hyp: one ne zero
-- statement:
--   The Hyp construction uses the one ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/InstFintypeHodgeBidegree.lean#L367-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/InstFintypeHodgeBidegree.lean#L367-L371

import Mathlib
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_8e.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_InstFintypeHodgeBidegree
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CechDR_cechDeRhamTotalCocyclesTwo_one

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR GlobalTheory.CatH
universe v u v' u'
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}

theorem GlobalTheory.HodgeCoh.Hyp.one_ne_zero (T : C) [Nontrivial (F.obj T)] : Hyp.one F ≠ 0 := by sorry
