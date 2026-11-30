-- Prove2me | Theorems.hex_b9.hex_a0.Thm_OAI_TreeEdit_BinaryLower_common_sublist_lower_bound
-- name    : OAI.TreeEdit.BinaryLower.common_sublist_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T16:18:31.212407+00:00
-- url     : https://prove2.me/theorems/b9a09fa9-5499-47f9-ad63-5bc1056e9e51
-- title:
--   Two sublists of one word share a long common sublist
-- statement:
--   If $u$ and $v$ are both sublists of a list $w$, then there is a common sublist $z$ of $u$ and $v$ with
--   $$
--   |u|+|v|\le|w|+|z| .
--   $$
--
--   This is inclusion–exclusion for the sets of positions used by $u$ and $v$ in $w$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/BinaryEdit/LCSCore.lean#L12-L44

import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower

theorem OAI.TreeEdit.BinaryLower.common_sublist_lower_bound {α : Type*} {u v w : List α}
    (hu : u.Sublist w) (hv : v.Sublist w) :
    ∃ z : List α, z.Sublist u ∧ z.Sublist v ∧
      u.length + v.length ≤ w.length + z.length := by sorry
