-- Prove2me | Theorems.hex_73.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_LevelAmb_mem_range_of_partLat
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb.mem_range_of_partLat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:34.797512+00:00
-- url     : https://prove2.me/theorems/73642a27-f733-5e6d-b226-2e929671db28
-- title:
--   Level Amb: mem range of part Lat
-- statement:
--   The Level Amb construction uses the mem range of part Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean#L33-L34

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

theorem Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb.mem_range_of_partLat {e : Matrix (Fin A.Dg) (Fin A.Dg) K} {y : Fin A.Dg → K} (hy : y ∈ A.partLat e) :
    y ∈ LinearMap.range e.mulVecLin := by sorry
