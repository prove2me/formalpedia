-- Prove2me | Theorems.hex_ad.hex_e8.Thm_Formalism_L2_Col_norm_deFr_std
-- name    : Formalism.L2.Col.norm_deFr_std
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:29:51.073515+00:00
-- url     : https://prove2.me/theorems/ade874a9-5ea9-52b1-b2b2-6fc3fe6f99fd
-- title:
--   Col: norm de Fr std
-- statement:
--   The Col construction uses the norm de Fr std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L381-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L381-L392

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
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.norm_deFr_std {E : Type} [Field E] (emb : ι → E →+* ℂ) (y : Frames (gramC (1 : Matrix (Fin n) (Fin n) E) emb))
    (hy : y.IsON) (τ : ι) :
    ‖deFr y τ‖ = 1 := by sorry
