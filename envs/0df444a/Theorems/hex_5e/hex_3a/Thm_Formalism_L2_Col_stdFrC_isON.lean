-- Prove2me | Theorems.hex_5e.hex_3a.Thm_Formalism_L2_Col_stdFrC_isON
-- name    : Formalism.L2.Col.stdFrC_isON
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:30:03.824818+00:00
-- url     : https://prove2.me/theorems/5e3af577-714f-527b-86c6-c2a5217e43aa
-- title:
--   Col: std Fr C is ON
-- statement:
--   The Col construction uses the std Fr C is ON property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L314-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L314-L314

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial
open Formalism.L2.DIV (VV)
open scoped ComplexOrder
variable {E K : Type} [Field E] [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.stdFrC_isON (emb : ι → E →+* ℂ) : (stdFrC (n := n) emb).IsON := by sorry
