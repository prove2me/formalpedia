-- Prove2me | Theorems.hex_8b.hex_79.Thm_Formalism_L2_Col_chiW_list_transvec
-- name    : Formalism.L2.Col.chiW_list_transvec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:54:17.081163+00:00
-- url     : https://prove2.me/theorems/8b79b10c-b1ce-57de-b974-86653716ed0f
-- title:
--   Col: chi W list transvec
-- statement:
--   The Col construction uses the chi W list transvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L279-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L279-L285

import Mathlib
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem Formalism.L2.Col.chiW_list_transvec (lam : DomWeight n) (L : List (Matrix.TransvectionStruct (Fin n) K)) :
    chiW K lam (L.map fun t => brpGL K t.toMatrix (by rw [t.det]; exact isUnit_one)).prod = 1 := by sorry
