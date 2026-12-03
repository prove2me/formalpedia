-- Prove2me | Theorems.hex_70.hex_d1.Thm_Formalism_L2_Col_firstValB_ne_zero
-- name    : Formalism.L2.Col.firstValB_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T07:00:02.771543+00:00
-- url     : https://prove2.me/theorems/70d1da87-2cc1-58e4-8303-22564fd6399c
-- title:
--   Col: first Val B ne zero
-- statement:
--   The Col construction uses the first Val B ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L632-L634
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L632-L634

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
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
open Module Module.End Formalism.L2.NCov
open Polynomial
variable {L : Type} [Field L]
variable {Pl : Type}

theorem Formalism.L2.Col.firstValB_ne_zero {K Pl : Type} [Field K] [CharZero K] (muV : Pl → Kˣ) {q : Pl → ℕ} (r m t : ℕ) {P : Pl}
    (hq : q P ≠ 0) : firstValB muV q r m t P ≠ 0 := by sorry
