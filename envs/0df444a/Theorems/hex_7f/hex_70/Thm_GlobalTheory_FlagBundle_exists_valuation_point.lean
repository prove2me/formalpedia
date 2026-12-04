-- Prove2me | Theorems.hex_7f.hex_70.Thm_GlobalTheory_FlagBundle_exists_valuation_point
-- name    : GlobalTheory.FlagBundle.exists_valuation_point
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:24:18.145599+00:00
-- url     : https://prove2.me/theorems/7f705df2-fb95-5f8a-bd71-58eb58c03802
-- title:
--   Flag Bundle: exists valuation point
-- statement:
--   The Flag Bundle construction uses the exists valuation point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FullFlagLiftGenericPointSpecializesResidue.lean#L14-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FullFlagLiftGenericPointSpecializesResidue.lean#L14-L41

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_0f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagCommonClosedPointOfGenericStatement
import Definitions.hex_8a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagLiftGenericPointSpecializesResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle

theorem GlobalTheory.FlagBundle.exists_valuation_point {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω) (y : M.Z) :
    ∃ (V : ValuationSubring Ω) (v : Sp V ⟶ M.Z), spMap (algebraMap V Ω) ≫ v = M.pt ∧
      v (IsLocalRing.closedPoint V) = y := by sorry
