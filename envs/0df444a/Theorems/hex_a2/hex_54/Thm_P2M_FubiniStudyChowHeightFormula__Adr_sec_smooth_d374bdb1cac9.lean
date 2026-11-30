-- Prove2me | Theorems.hex_a2.hex_54.Thm_P2M_FubiniStudyChowHeightFormula__Adr_sec_smooth_d374bdb1cac9
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_sec_smooth_d374bdb1cac9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:08:12.399995+00:00
-- url     : https://prove2.me/theorems/a254796e-4512-5a13-a641-e772aceb7ef9
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr sec smooth d374bdb1cac9: P2 M Fubini Study Chow Height Formula  Adr sec smooth d374bdb1cac9
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr sec smooth d374bdb1cac9 construction uses the P2 M Fubini Study Chow Height Formula  Adr sec smooth d374bdb1cac9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L151-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L151-L158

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_sec_smooth_d374bdb1cac9 (hs : Smooth s) (U : X.affineOpens) : Algebra.Smooth R (Sec s U.1) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«sec_smooth» := P2M_FubiniStudyChowHeightFormula__Adr_sec_smooth_d374bdb1cac9
