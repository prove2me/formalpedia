-- Prove2me | Theorems.hex_4e.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_LevelAmb_frame_scale_unit
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb.frame_scale_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:59:52.954158+00:00
-- url     : https://prove2.me/theorems/4eedc488-e452-5a3a-b51b-7a853dc369b3
-- title:
--   Level Amb: frame scale unit
-- statement:
--   The Level Amb construction uses the frame scale unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean#L66-L73

import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_0c.hex_80.Def_Lemmata_GeneralBFactThirdAlt_Imports
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K]
open Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
variable [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)

theorem Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb.frame_scale_unit (h : ℕ) (hh : 0 < h) (hF : A.FramesG) (v : InfinitePlace K) :
    IsUnit ((Formalism.BranchingDeterminantCap.scaleFrame (Real.sqrt h) A.Xg) v).det := by sorry
