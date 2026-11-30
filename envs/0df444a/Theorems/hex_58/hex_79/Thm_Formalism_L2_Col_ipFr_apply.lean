-- Prove2me | Theorems.hex_58.hex_79.Thm_Formalism_L2_Col_ipFr_apply
-- name    : Formalism.L2.Col.ipFr_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:41:59.574687+00:00
-- url     : https://prove2.me/theorems/58797664-5db2-5f8b-9c2f-c697f1defe4c
-- title:
--   Col: ip Fr apply
-- statement:
--   The Col construction uses the ip Fr apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L361-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean#L361-L362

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
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.ipFr_apply (G : ι → Matrix (Fin n) (Fin n) ℂ) (lam : ι → DomWeight n) (o : Frames G) (f g : Frames G → ℂ) :
    ipFr G lam o f g = nfAll lam (polOf G (shiftOf lam) o g) (polOf G (shiftOf lam) o f) := by sorry
