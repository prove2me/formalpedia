-- Prove2me | Theorems.hex_9c.hex_48.Thm_Formalism_L2_Col_chiW_pow
-- name    : Formalism.L2.Col.chiW_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:53:59.552575+00:00
-- url     : https://prove2.me/theorems/9c488e02-782c-595b-8c90-b08d4293791c
-- title:
--   Col: chi W pow
-- statement:
--   The Col construction uses the chi W pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L300-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L300-L319

import Mathlib
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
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
open Formalism.BasicNotions Formalism.L2.DIV
variable (K : Type) [Field K] [CharZero K] {n : ℕ}

theorem Formalism.L2.Col.chiW_pow (lam : DomWeight n) (g : GL (Fin n) K) :
    chiW K lam g ^ n = ((g : Matrix (Fin n) (Fin n) K).det) ^ (wsum lam * (dimW K lam : ℤ)) := by sorry
