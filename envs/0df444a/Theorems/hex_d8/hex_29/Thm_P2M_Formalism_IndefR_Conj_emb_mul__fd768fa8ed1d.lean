-- Prove2me | Theorems.hex_d8.hex_29.Thm_P2M_Formalism_IndefR_Conj_emb_mul__fd768fa8ed1d
-- name    : P2M_Formalism_IndefR_Conj_emb_mul__fd768fa8ed1d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:59:59.205736+00:00
-- url     : https://prove2.me/theorems/d829be2a-f58c-5a68-a4cc-8e33c9fba03a
-- title:
--   P2 M Formalism Indef R Conj emb mul  fd768fa8ed1d: P2 M Formalism Indef R Conj emb mul  fd768fa8ed1d
-- statement:
--   The P2 M Formalism Indef R Conj emb mul  fd768fa8ed1d construction uses the P2 M Formalism Indef R Conj emb mul  fd768fa8ed1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ConjLemmas.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ConjLemmas.lean#L14-L17

import Definitions.hex_b2.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_IsThPKernelSigBase
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ed.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjLemmas
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.FrobeniusOrbits
open Formalism Formalism.IndefR Formalism.IndefR.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_IndefR_Conj_emb_mul__fd768fa8ed1d (g g' : D.R.GG) (x : D.host.E) :
    D.host.emb (g * g') x = D.host.emb g (D.host.sigmaOf g' x) := by sorry

alias «Formalism».«IndefR».«Conj».«emb_mul'» := P2M_Formalism_IndefR_Conj_emb_mul__fd768fa8ed1d
