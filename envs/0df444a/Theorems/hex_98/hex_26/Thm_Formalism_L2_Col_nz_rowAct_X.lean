-- Prove2me | Theorems.hex_98.hex_26.Thm_Formalism_L2_Col_nz_rowAct_X
-- name    : Formalism.L2.Col.nz_rowAct_X
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:53:29.449509+00:00
-- url     : https://prove2.me/theorems/982671be-6e6d-5b2b-87fb-05f0f9782028
-- title:
--   Col: nz row Act X
-- statement:
--   The Col construction uses the nz row Act X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZc.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZc.lean#L20-L28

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

theorem Formalism.L2.Col.nz_rowAct_X (s : Equiv.Perm (Fin n)) (v : Fin n × Fin n) :
    rowAct K (n := n) (pM K s)ᵀ (X v) = X (s v.1, v.2) := by sorry
