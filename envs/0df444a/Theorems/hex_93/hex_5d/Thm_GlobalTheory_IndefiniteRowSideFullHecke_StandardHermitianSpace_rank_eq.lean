-- Prove2me | Theorems.hex_93.hex_5d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardHermitianSpace_rank_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace.rank_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:55:36.351457+00:00
-- url     : https://prove2.me/theorems/935d9585-644d-5918-aa45-a06e174c08b4
-- title:
--   Standard Hermitian Space: rank eq
-- statement:
--   The Standard Hermitian Space construction uses the rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/StandardHermitianSpace.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/StandardHermitianSpace.lean#L24-L25

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c0.hex_00.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_StandardHermitianSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice NumberField Formalism.IndefR.Links
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace.rank_eq (i : Fin D.R.m) : (Vc D i).rank = D.R.nV := by sorry
