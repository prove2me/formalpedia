-- Prove2me | Theorems.hex_93.hex_69.Thm_P2M_FubiniStudyChowHeightFormula__Adr___eq_9b3be96c604b
-- name    : P2M_FubiniStudyChowHeightFormula__Adr___eq_9b3be96c604b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:08:25.933266+00:00
-- url     : https://prove2.me/theorems/9369ba07-5aa8-4cf9-a195-6b98fbdf9790
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr   eq 9b3be96c604b: P2 M Fubini Study Chow Height Formula  Adr   eq 9b3be96c604b
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr   eq 9b3be96c604b construction uses the P2 M Fubini Study Chow Height Formula  Adr   eq 9b3be96c604b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L298-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L298-L300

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

theorem P2M_FubiniStudyChowHeightFormula__Adr___eq_9b3be96c604b (U : X.affineOpens) {T : Thick (dp0 R) s} (a b : bas s U ⟶ T) (c : Sec s U.1) :
    T.π (a.φ c) = T.π (b.φ c) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«π_eq» := P2M_FubiniStudyChowHeightFormula__Adr___eq_9b3be96c604b
