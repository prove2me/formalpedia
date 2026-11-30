-- Prove2me | Theorems.hex_6d.hex_88.Thm_Formalism_L2_Col_nablaSq_eq_delSq
-- name    : Formalism.L2.Col.nablaSq_eq_delSq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:58:36.014542+00:00
-- url     : https://prove2.me/theorems/6d88fe4b-6006-4178-9b94-e944d537a8d5
-- title:
--   Col: nabla Sq eq del Sq
-- statement:
--   The Col construction uses the nabla Sq eq del Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L432-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L432-L433

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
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
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.nablaSq_eq_delSq (K : Type) [Field K] [CharZero K] (lam : DomWeight n) : nablaSq K n lam = delSq K n lam := by sorry
