-- Prove2me | Theorems.hex_aa.hex_f7.Thm_GlobalTheory_FlatTors_TorsMapExists_pairF_trans
-- name    : GlobalTheory.FlatTors.TorsMapExists.pairF_trans
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:50:12.928085+00:00
-- url     : https://prove2.me/theorems/aaf7ff93-df07-58c0-8d58-81a2feccb377
-- title:
--   Tors Map Exists: pair F trans
-- statement:
--   The Tors Map Exists construction uses the pair F trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIsTorsMap.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIsTorsMap.lean#L38-L46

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

theorem GlobalTheory.FlatTors.TorsMapExists.pairF_trans {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {W : (Sp R).Opens} {ψW : PsiOn D W} {k : ℕ}
    {F : Type} [Field F] [Algebra (FractionRing R) F]
    {T T' : Over W.toScheme} {a : T' ⟶ T} {x : Sp F ⟶ T'.left} {p : QkPtW D W ψW k T} {p' : QkPtW D W ψW k T'}
    {q : QkPt D F k} (h : QkPtW.IsPull a p p') (h' : QkPtW.IsPullF F x p' q) :
    QkPtW.IsPullF F (x ≫ a.left) p q := by sorry
