-- Prove2me | Theorems.hex_d0.hex_a2.Thm_Formalism_BasicNotions_hNeZero_of_hP_ne_zero
-- name    : Formalism.BasicNotions.hNeZero_of_hP_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:24:07.021726+00:00
-- url     : https://prove2.me/theorems/d0a2f73e-2614-515f-9d91-d9dc5b43ce22
-- title:
--   Basic Notions: h Ne Zero of h P ne zero
-- statement:
--   The Basic Notions construction uses the h Ne Zero of h P ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1400-L1414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1400-L1414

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

theorem Formalism.BasicNotions.hNeZero_of_hP_ne_zero (D : D7) (p : ℕ) (hp : p.Prime) (hc : Formalism.MainNotions.G.IsResidueClassZero D p)
    (h : Formalism.MainNotions.G.HEv D p) : HNeZero D.host p := by sorry
