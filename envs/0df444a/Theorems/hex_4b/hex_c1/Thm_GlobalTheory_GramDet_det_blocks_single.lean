-- Prove2me | Theorems.hex_4b.hex_c1.Thm_GlobalTheory_GramDet_det_blocks_single
-- name    : GlobalTheory.GramDet.det_blocks_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:02:23.050296+00:00
-- url     : https://prove2.me/theorems/4bc181e6-65b0-5132-b024-5c7b6706dfec
-- title:
--   Gram Det: det blocks single
-- statement:
--   The Gram Det construction uses the det blocks single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramDetJoinedFamilyEqPmNormDifference.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramDetJoinedFamilyEqPmNormDifference.lean#L25-L34

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_5d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramDetJoinedFamilyEqPmNormDifference
import Theorems.hex_5c.hex_51.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_adjugate
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
open GlobalTheory GlobalTheory.GramDet

theorem GlobalTheory.GramDet.det_blocks_single {E : Type} [CommRing E] {n : Type} [Fintype n] [DecidableEq n]
    (Z Y : Matrix n n E) (l : n) (c c' : E) (hZ : IsUnit Z.det) :
    (Matrix.fromBlocks Z (Matrix.single l l c) (Matrix.single l l c') Y).det
      = Z.det * Y.det - c * c' * (Z.adjugate l l * Y.adjugate l l) := by sorry
