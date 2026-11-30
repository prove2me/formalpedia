-- Prove2me | Theorems.hex_5d.hex_b1.Thm_GlobalTheory_PtClosed_fromSpec_Sp_eq
-- name    : GlobalTheory.PtClosed.fromSpec_Sp_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:25.489428+00:00
-- url     : https://prove2.me/theorems/5db134c4-5e55-5a5c-868d-af91df01274a
-- title:
--   Pt Closed: from Spec Sp eq
-- statement:
--   The Pt Closed construction uses the from Spec Sp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealKilledByRingMapsWithPropertyLeKerApp.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealKilledByRingMapsWithPropertyLeKerApp.lean#L8-L14

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsKillIdeal
import Definitions.hex_b7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealKilledByRingMapsWithPropertyLeKerApp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PtClosed
open GlobalTheory GlobalTheory.PtClosed

theorem GlobalTheory.PtClosed.fromSpec_Sp_eq (R' : Type) [CommRing R'] {W : (Sp R').Opens} (hW : IsAffineOpen W) :
    hW.fromSpec = spMap ((Scheme.ΓSpecIso (CommRingCat.of R')).inv ≫
      (Sp R').presheaf.map (homOfLE le_top : W ⟶ ⊤).op).hom := by sorry
