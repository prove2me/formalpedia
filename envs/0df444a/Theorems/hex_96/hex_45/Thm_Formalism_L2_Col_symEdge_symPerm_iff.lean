-- Prove2me | Theorems.hex_96.hex_45.Thm_Formalism_L2_Col_symEdge_symPerm_iff
-- name    : Formalism.L2.Col.symEdge_symPerm_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:01:06.182438+00:00
-- url     : https://prove2.me/theorems/9645a671-927c-598e-bc8f-ea39459841e1
-- title:
--   Col: sym Edge sym Perm iff
-- statement:
--   The Col construction uses the sym Edge sym Perm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSym.lean#L193-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSym.lean#L193-L203

import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {κ : Type} [CommRing κ] {K : Type} [Field K]

theorem Formalism.L2.Col.symEdge_symPerm_iff {n k rS : ℕ} (hn : n = k + 2 * rS + 1) (i j : Fin n) :
    Formalism.L2.DIV.symEdge rS k (symPerm n k rS i) (symPerm n k rS j) ↔
      (i.val + 1 = j.val ∧ j.val < n ∧ i.val ∈ SPsymF n k) := by sorry
