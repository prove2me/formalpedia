-- Prove2me | Theorems.hex_4b.hex_bc.Thm_GlobalTheory_TorusModel_pt_ext
-- name    : GlobalTheory.TorusModel.pt_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:35.556366+00:00
-- url     : https://prove2.me/theorems/4bbc0e0c-a2c0-48a4-af93-9fb7c71eb472
-- title:
--   Torus Model: pt ext
-- statement:
--   The Torus Model construction uses the pt ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsSmulPtSmulPt.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsSmulPtSmulPt.lean#L18-L25

import Mathlib
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.TorusExt GlobalTheory.FormalPoint
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T T' : Over (Spec (CommRingCat.of R))}

theorem GlobalTheory.TorusModel.pt_ext {g g' : GtPt D T} (hb : g.b = g'.b)
    (h : ∀ χ y J, Good D.P.L y J → cv g χ y J = cv g' χ y J) : g = g' := by sorry
