-- Prove2me | Theorems.hex_ca.hex_bd.Thm_GlobalTheory_Mem_Top_Bl_OXModel_isGeoOf_set
-- name    : GlobalTheory.Mem.Top.Bl.OXModel.isGeoOf_set
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:44:54.22432+00:00
-- url     : https://prove2.me/theorems/cabdfcdb-1bed-50e6-96ce-bafad7c72202
-- title:
--   OXModel: is Geo Of set
-- statement:
--   The OXModel construction uses the is Geo Of set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotLamAreShift.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotLamAreShift.lean#L21-L24

import Mathlib
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OverIx
import Definitions.hex_a4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotLamAreShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.OXModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Mem.Top.Bl.OXModel.isGeoOf_set {D : D7} {Q : GlobalTheory.ShFam.KitClass D} {J c} {X : DivX D} (h : GlobalTheory.ShFam.IsGeoOf Q J c X) (l)
    (t : GlobalTheory.ShFam.Pad.SurfSt) : GlobalTheory.ShFam.IsGeoOf Q J c (t.put (setLam X l)) := by sorry
