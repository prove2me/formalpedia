-- Prove2me | Theorems.hex_53.hex_3b.Thm_OAI_TreeEdit_BinaryLower_TaggedNonsplit_nonsplit_loss_bound_nat
-- name    : OAI.TreeEdit.BinaryLower.TaggedNonsplit.nonsplit_loss_bound_nat
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T16:13:43.976017+00:00
-- url     : https://prove2.me/theorems/533bfd7a-16e3-42ed-9c17-011d96383177
-- title:
--   Loss counting over nonsplit rows
-- statement:
--   Let $N$ matches be assigned to rows $\mathrm{row}(i)<T$, with $n_r$ matches in row $r$. Let $S\subseteq\{0..T-1\}$, $W,d\in\mathbb R$, with $n_r\le W$ for all rows and $n_r\le W-d$ for rows $r\notin S$. Then
--   $$
--   d\,(T-|S|)\le TW-N .
--   $$
--
--   Every row outside $S$ loses at least $d$ of its capacity $W$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/BinaryEdit/TaggedNonsplit.lean#L159-L195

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

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.TaggedNonsplit
open scoped BigOperators

theorem OAI.TreeEdit.BinaryLower.TaggedNonsplit.nonsplit_loss_bound_nat {N T : ℕ} (row : Fin N → ℕ)
    (S : Finset ℕ) (W d : ℝ)
    (hrow : ∀ i, row i < T) (hS : S ⊆ Finset.range T)
    (hcapacity : ∀ r < T, (natRowCount row r : ℝ) ≤ W)
    (hnonsplit : ∀ r < T, r ∉ S → (natRowCount row r : ℝ) ≤ W - d) :
    d * ((T : ℝ) - S.card) ≤ (T : ℝ) * W - N := by sorry
