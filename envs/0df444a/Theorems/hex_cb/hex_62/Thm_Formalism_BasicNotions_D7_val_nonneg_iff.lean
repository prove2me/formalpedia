-- Prove2me | Theorems.hex_cb.hex_62.Thm_Formalism_BasicNotions_D7_val_nonneg_iff
-- name    : Formalism.BasicNotions.D7.val_nonneg_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:07:13.229479+00:00
-- url     : https://prove2.me/theorems/cb629f3b-f5ff-4a2e-8159-4a3d39ccf04c
-- title:
--   D7: val nonneg iff
-- statement:
--   The D7 construction uses the val nonneg iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1262-L1273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1262-L1273

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.D7
variable (D : D7)

theorem Formalism.BasicNotions.D7.val_nonneg_iff (w : D.what₂.places.Pl) (x : D.what₂.LL) :
    (0 : WithTop ℤ) ≤ D.what₂.places.val w x ↔ (D.plEq w).valuation D.what₂.LL x ≤ 1 := by sorry
