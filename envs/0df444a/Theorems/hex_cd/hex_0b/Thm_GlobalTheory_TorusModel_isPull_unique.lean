-- Prove2me | Theorems.hex_cd.hex_0b.Thm_GlobalTheory_TorusModel_isPull_unique
-- name    : GlobalTheory.TorusModel.isPull_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:03:43.097838+00:00
-- url     : https://prove2.me/theorems/cd0bbe1a-d9f4-419c-bb73-bfac1e338a54
-- title:
--   Torus Model: is Pull unique
-- statement:
--   The Torus Model construction uses the is Pull unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsSmulPtSmulPt.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsSmulPtSmulPt.lean#L81-L84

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

theorem GlobalTheory.TorusModel.isPull_unique {k : T' ⟶ T} {g : GtPt D T} {h h' : GtPt D T'} (e : GtPt.IsPull k.left g h)
    (e' : GtPt.IsPull k.left g h') : h = h' := by sorry
