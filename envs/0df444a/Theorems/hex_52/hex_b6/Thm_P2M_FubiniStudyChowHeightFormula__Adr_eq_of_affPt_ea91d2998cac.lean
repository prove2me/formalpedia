-- Prove2me | Theorems.hex_52.hex_b6.Thm_P2M_FubiniStudyChowHeightFormula__Adr_eq_of_affPt_ea91d2998cac
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_eq_of_affPt_ea91d2998cac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:10.786471+00:00
-- url     : https://prove2.me/theorems/52b604d4-bb99-5aa8-9d8e-f923496e6d1d
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr eq of aff Pt ea91d2998cac: P2 M Fubini Study Chow Height Formula  Adr eq of aff Pt ea91d2998cac
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr eq of aff Pt ea91d2998cac construction uses the P2 M Fubini Study Chow Height Formula  Adr eq of aff Pt ea91d2998cac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L235-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L235-L239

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_eq_of_affPt_ea91d2998cac (U : X.affineOpens) {B : Type} [CommRing B] {f g : Sec s U.1 →+* B}
    (h : spMap f ≫ affPt s U = spMap g ≫ affPt s U) : f = g := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«eq_of_affPt» := P2M_FubiniStudyChowHeightFormula__Adr_eq_of_affPt_ea91d2998cac
