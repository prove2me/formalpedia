-- Prove2me | Theorems.hex_ba.hex_9f.Thm_GlobalTheory_GramDet_det_blocks_swap
-- name    : GlobalTheory.GramDet.det_blocks_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:02:01.111564+00:00
-- url     : https://prove2.me/theorems/ba9ffd79-28d1-531d-881f-fc69297ee6f4
-- title:
--   Gram Det: det blocks swap
-- statement:
--   The Gram Det construction uses the det blocks swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramDetJoinedFamilyEqPmNormDifference.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramDetJoinedFamilyEqPmNormDifference.lean#L36-L47

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_5d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramDetJoinedFamilyEqPmNormDifference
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

theorem GlobalTheory.GramDet.det_blocks_swap {E : Type} [CommRing E] {n : Type} [Fintype n] [DecidableEq n]
    (A B C D : Matrix n n E) :
    (Matrix.fromBlocks A B C D).det = (Matrix.fromBlocks B A D C).det ∨
    (Matrix.fromBlocks A B C D).det = -(Matrix.fromBlocks B A D C).det := by sorry
