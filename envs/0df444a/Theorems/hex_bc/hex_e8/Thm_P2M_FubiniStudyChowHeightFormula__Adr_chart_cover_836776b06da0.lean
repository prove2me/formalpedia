-- Prove2me | Theorems.hex_bc.hex_e8.Thm_P2M_FubiniStudyChowHeightFormula__Adr_chart_cover_836776b06da0
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_chart_cover_836776b06da0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:32.261076+00:00
-- url     : https://prove2.me/theorems/bce8d329-1d57-5612-9c41-58921f0178f8
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr chart cover 836776b06da0: P2 M Fubini Study Chow Height Formula  Adr chart cover 836776b06da0
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr chart cover 836776b06da0 construction uses the P2 M Fubini Study Chow Height Formula  Adr chart cover 836776b06da0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L160-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L160-L206

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}

theorem P2M_FubiniStudyChowHeightFormula__Adr_chart_cover_836776b06da0 (hs : Smooth s) : ⨆ U : Chart s, U.1.1 = ⊤ := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«chart_cover» := P2M_FubiniStudyChowHeightFormula__Adr_chart_cover_836776b06da0
