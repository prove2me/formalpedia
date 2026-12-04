-- Prove2me | Theorems.hex_c9.hex_2b.Thm_GlobalTheory_FlatTors_TorsMapExists_isPull_trans
-- name    : GlobalTheory.FlatTors.TorsMapExists.isPull_trans
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:02:20.385685+00:00
-- url     : https://prove2.me/theorems/c92bfcd2-03bd-5f23-a5ae-d985ec17848c
-- title:
--   Tors Map Exists: is Pull trans
-- statement:
--   The Tors Map Exists construction uses the is Pull trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIsTorsMap.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIsTorsMap.lean#L17-L21

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_f0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionPairRepresentativeStatement
import Definitions.hex_9a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionHomImageStatement
import Definitions.hex_54.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsTorsMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlatTors GlobalTheory.FlatTors.TorsMapExists
open ReciprocityTheory.ChartRestriction.G.DVR

theorem GlobalTheory.FlatTors.TorsMapExists.isPull_trans {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T T' T'' : Over (Sp R)}
    {a : T'.left ⟶ T.left} {b : T''.left ⟶ T'.left} {g : GtPt D T} {g' : GtPt D T'} {g'' : GtPt D T''}
    (h : GtPt.IsPull a g g') (h' : GtPt.IsPull b g' g'') : GtPt.IsPull (b ≫ a) g g'' := by sorry
