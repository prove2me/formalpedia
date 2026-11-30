-- Prove2me | Theorems.hex_4c.hex_7a.Thm_OAI_TreeEdit_BinaryLower_Branching_pow_le_activeLeafCount
-- name    : OAI.TreeEdit.BinaryLower.Branching.pow_le_activeLeafCount
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T16:32:48.987445+00:00
-- url     : https://prove2.me/theorems/4c7a59c3-e9ee-4246-bfa0-19ca5470d771
-- title:
--   Branching active nodes have many active descendants
-- statement:
--   Let $\mathcal A$ be a predicate on the nodes of a complete ordered tree. Suppose every active internal node of the subtree of $v$ within height $h$ has at least $k$ active children, and $v$ is active. Then
--   $$
--   k^h\le\#\{\text{active descendants of }v\text{ exactly }h\text{ levels below}\}.
--   $$
--
--   Branching at least $k$ at each level multiplies the number of active nodes by $k$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/BinaryEdit/Branching.lean#L34-L58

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
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.Branching
variable {α : Type*} [Fintype α]

theorem OAI.TreeEdit.BinaryLower.Branching.pow_le_activeLeafCount (A : List α → Prop) (k h : ℕ)
    (v : List α) (hbranch : BranchesAtLeast A k v h) (hv : A v) :
    k ^ h ≤ activeLeafCount A v h := by sorry
