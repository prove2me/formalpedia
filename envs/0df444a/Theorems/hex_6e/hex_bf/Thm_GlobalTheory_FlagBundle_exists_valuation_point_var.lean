-- Prove2me | Theorems.hex_6e.hex_bf.Thm_GlobalTheory_FlagBundle_exists_valuation_point_var
-- name    : GlobalTheory.FlagBundle.exists_valuation_point_var
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:24:07.892603+00:00
-- url     : https://prove2.me/theorems/6ebf67de-bebe-5679-b203-198d9fc14208
-- title:
--   Flag Bundle: exists valuation point var
-- statement:
--   The Flag Bundle construction uses the exists valuation point var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FullFlagLiftGenericPointSpecializesResidue.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FullFlagLiftGenericPointSpecializesResidue.lean#L43-L46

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

theorem GlobalTheory.FlagBundle.exists_valuation_point_var {F : Type} [Field F] (Y : Var F) (y : Y.X) :
    ∃ (V : ValuationSubring Y.Fn) (v : Sp V ⟶ Y.X), spMap (algebraMap V Y.Fn) ≫ v = (ratOf Y).pt ∧
      v (IsLocalRing.closedPoint V) = y := by sorry
