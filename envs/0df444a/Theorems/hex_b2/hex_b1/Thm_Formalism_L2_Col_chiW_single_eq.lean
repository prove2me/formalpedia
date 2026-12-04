-- Prove2me | Theorems.hex_b2.hex_b1.Thm_Formalism_L2_Col_chiW_single_eq
-- name    : Formalism.L2.Col.chiW_single_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:54:03.340298+00:00
-- url     : https://prove2.me/theorems/b2b12a0b-f40a-576d-b945-f0ce4a19b48e
-- title:
--   Col: chi W single eq
-- statement:
--   The Col construction uses the chi W single eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L232-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L232-L244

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

theorem Formalism.L2.Col.chiW_single_eq (lam : DomWeight n) (a b : Fin n) (t : Kˣ) :
    chiW K lam (brpDiag K (Pi.mulSingle a t)) = chiW K lam (brpDiag K (Pi.mulSingle b t)) := by sorry
