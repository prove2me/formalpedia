-- Prove2me | Theorems.hex_83.hex_9c.Thm_OAI_TreeEdit_BinaryLower_FiniteTree_row_deficit_charge
-- name    : OAI.TreeEdit.BinaryLower.FiniteTree.row_deficit_charge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T16:09:46.347769+00:00
-- url     : https://prove2.me/theorems/839c4943-d181-4134-bcc6-e70e89bae1d8
-- title:
--   Charging a deficit to half of the children
-- statement:
--   Let $\delta_1,\dots,\delta_m\ge0$, $q\ge0$, and let $\mathrm{bad}\subseteq\{1..m\}$ satisfy $\delta_i\ge q$ for $i\in\mathrm{bad}$ and $m\le2|\mathrm{bad}|$. Then
--   $$
--   \frac{m\,q}2\le\sum_{i=1}^m\delta_i .
--   $$
--
--   If at least half of the children each lose $q$, the total loss is at least $mq/2$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/BinaryEdit/FiniteSeparationArithmetic.lean#L13-L29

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

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.FiniteTree

theorem OAI.TreeEdit.BinaryLower.FiniteTree.row_deficit_charge {m : ℕ} (bad : Finset (Fin m))
    (δ : Fin m → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hnonneg : ∀ i, 0 ≤ δ i) (hbad : ∀ i ∈ bad, q ≤ δ i)
    (hhalf : m ≤ 2 * bad.card) :
    (m : ℝ) * q / 2 ≤ ∑ i, δ i := by sorry
