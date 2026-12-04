-- Prove2me | Theorems.hex_9b.hex_30.Thm_GlobalTheory_IotaExists_existsUnique_iota
-- name    : GlobalTheory.IotaExists.existsUnique_iota
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:55:02.082313+00:00
-- url     : https://prove2.me/theorems/9b30ae4d-08cc-58fa-ad49-fc53476b9aa3
-- title:
--   Iota Exists: exists Unique iota
-- statement:
--   The Iota Exists construction uses the exists Unique iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueIota.lean#L33-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueIota.lean#L33-L60

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IotaPointsAdditive
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueIota
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.IotaExists
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorsionFormCompare
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {W : (Spec (CommRingCat.of R)).Opens}

theorem GlobalTheory.IotaExists.existsUnique_iota (hB : D.TauBimult) (ψW : PsiOn D W) (T : Over W.toScheme) (y : D.X) :
    ∃! g : GtPt D (overW W T), GtPt.IsIotaW ψW y g := by sorry
