-- Prove2me | Theorems.hex_6b.hex_34.Thm_Formalism_L2_Col_stdFr_isON
-- name    : Formalism.L2.Col.stdFr_isON
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:49:24.878176+00:00
-- url     : https://prove2.me/theorems/6b342e56-07a6-5e77-bfb7-18588a1ca9ef
-- title:
--   Col: std Fr is ON
-- statement:
--   The Col construction uses the std Fr is ON property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L31-L31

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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.stdFr_isON : (stdFr (ι := ι) (n := n)).IsON := by sorry
