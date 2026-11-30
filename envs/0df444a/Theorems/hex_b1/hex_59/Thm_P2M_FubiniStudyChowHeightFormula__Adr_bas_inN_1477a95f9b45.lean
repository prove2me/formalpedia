-- Prove2me | Theorems.hex_b1.hex_59.Thm_P2M_FubiniStudyChowHeightFormula__Adr_bas_inN_1477a95f9b45
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_bas_inN_1477a95f9b45
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:32.022987+00:00
-- url     : https://prove2.me/theorems/b15925d7-beb3-5cc9-a985-d2b37e699407
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr bas in N 1477a95f9b45: P2 M Fubini Study Chow Height Formula  Adr bas in N 1477a95f9b45
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr bas in N 1477a95f9b45 construction uses the P2 M Fubini Study Chow Height Formula  Adr bas in N 1477a95f9b45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L223-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L223-L233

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_bas_inN_1477a95f9b45 (U : Chart s) : InN κ (bas s U.1) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«bas_inN» := P2M_FubiniStudyChowHeightFormula__Adr_bas_inN_1477a95f9b45
