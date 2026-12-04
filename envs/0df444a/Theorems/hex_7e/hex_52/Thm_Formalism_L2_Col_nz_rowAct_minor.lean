-- Prove2me | Theorems.hex_7e.hex_52.Thm_Formalism_L2_Col_nz_rowAct_minor
-- name    : Formalism.L2.Col.nz_rowAct_minor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:44:17.847767+00:00
-- url     : https://prove2.me/theorems/7e52c12c-9322-5721-811d-e4373def45aa
-- title:
--   Col: nz row Act minor
-- statement:
--   The Col construction uses the nz row Act minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZc.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZc.lean#L30-L38

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] {n : ℕ}

theorem Formalism.L2.Col.nz_rowAct_minor (s : Equiv.Perm (Fin n)) (i : ℕ) (hi : i ≤ n) :
    rowAct K (n := n) (pM K s)ᵀ (lpMinor K i hi hi) =
      (Matrix.of fun p q : Fin i => (X (s (Fin.castLE hi p), Fin.castLE hi q) : MvPolynomial (Fin n × Fin n) K)).det := by sorry
