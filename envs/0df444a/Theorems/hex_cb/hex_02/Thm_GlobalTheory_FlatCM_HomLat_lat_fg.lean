-- Prove2me | Theorems.hex_cb.hex_02.Thm_GlobalTheory_FlatCM_HomLat_lat_fg
-- name    : GlobalTheory.FlatCM.HomLat.lat_fg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-11T06:25:56.736514+00:00
-- url     : https://prove2.me/theorems/cb026fd9-6356-595c-adf5-c6aa1fea41c1
-- title:
--   Hom Lat: lat fg
-- statement:
--   The Hom Lat construction uses the lat fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLinearHomCoordinateLatticeFg.lean#L15-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLinearHomCoordinateLatticeFg.lean#L15-L60

import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_ad.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRosatiCoordinatesDivisibleOfPowStatement
import Definitions.hex_f5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmHomGramMatrixDetNeZeroDefiniteStatement
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLinearHomCoordinateLatticeFg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.HomLat

theorem GlobalTheory.FlatCM.HomLat.lat_fg : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
    GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p : ℕ)
    (X : GlobalTheory.CM.CMObj H K ρ σ₁ p 0),
    (GlobalTheory.FlatCM.HomLat.lat X).FG := by sorry
