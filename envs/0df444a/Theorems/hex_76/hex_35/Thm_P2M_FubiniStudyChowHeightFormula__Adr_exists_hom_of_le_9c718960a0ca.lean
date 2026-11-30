-- Prove2me | Theorems.hex_76.hex_35.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_hom_of_le_9c718960a0ca
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_exists_hom_of_le_9c718960a0ca
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:05:09.621886+00:00
-- url     : https://prove2.me/theorems/7635ca46-d5d2-52ad-870b-361de7925b81
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr exists hom of le 9c718960a0ca: P2 M Fubini Study Chow Height Formula  Adr exists hom of le 9c718960a0ca
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr exists hom of le 9c718960a0ca construction uses the P2 M Fubini Study Chow Height Formula  Adr exists hom of le 9c718960a0ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L241-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L241-L253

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_exists_hom_of_le_9c718960a0ca (U : X.affineOpens) {B : Type} [CommRing B] (x : Sp B ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U.1) :
    ∃ f : Sec s U.1 →+* B, spMap f ≫ affPt s U = x := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«exists_hom_of_le» := P2M_FubiniStudyChowHeightFormula__Adr_exists_hom_of_le_9c718960a0ca
