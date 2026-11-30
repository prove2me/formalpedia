-- Prove2me | Theorems.hex_87.hex_53.Thm_OAI_TreeEdit_BinaryLower_TreeDistortion_FiniteMass_character_multiplier_average
-- name    : OAI.TreeEdit.BinaryLower.TreeDistortion.FiniteMass.character_multiplier_average
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T16:29:56.553226+00:00
-- url     : https://prove2.me/theorems/8753c821-12ef-4a66-a993-f5c9b0a4ccd6
-- title:
--   Average of the translation multiplier of a character
-- statement:
--   Let $A$ be a finite abelian group and $\chi$ a character of $A$. Then
--   $$
--   \frac1{|A|}\sum_{z\in A}|1-\chi(z)|^2=\begin{cases}0,&\chi\text{ trivial},\\2,&\text{otherwise}.\end{cases}
--   $$
--
--   Averaged over all translations, a nontrivial character sees a multiplier of $2$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/BinaryEdit/SparseActivity.lean#L300-L319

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

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower
open scoped BigOperators
open Classical

theorem OAI.TreeEdit.BinaryLower.TreeDistortion.FiniteMass.character_multiplier_average {A : Type*} [AddCommGroup A] [Fintype A]
    (χ : AddChar A ℂ) :
    (∑ z : A, ‖1 - χ z‖ ^ 2) / (Fintype.card A : ℝ) =
      if χ = 0 then 0 else 2 := by sorry
