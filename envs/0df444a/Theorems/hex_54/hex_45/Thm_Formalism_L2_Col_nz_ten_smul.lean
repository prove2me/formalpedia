-- Prove2me | Theorems.hex_54.hex_45.Thm_Formalism_L2_Col_nz_ten_smul
-- name    : Formalism.L2.Col.nz_ten_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:54:01.130509+00:00
-- url     : https://prove2.me/theorems/544518f6-d81d-566e-8dff-d4898a62a363
-- title:
--   Col: nz ten smul
-- statement:
--   The Col construction uses the nz ten smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZc.lean#L209-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZc.lean#L209-L213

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
variable (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.nz_ten_smul (c : ι → K) (f : ι → MvPolynomial (Fin n × Fin n) K) :
    ten (fun τ => c τ • f τ) = (∏ τ, c τ) • ten f := by sorry
