-- Prove2me | Theorems.hex_52.hex_09.Thm_Formalism_IndefR_Conj_labOf_embLL
-- name    : Formalism.IndefR.Conj.labOf_embLL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:47:24.16728+00:00
-- url     : https://prove2.me/theorems/5209b885-5f2e-49b0-9d70-3e469ae5c603
-- title:
--   Conj: lab Of emb LL
-- statement:
--   The Conj construction uses the lab Of emb LL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ConjLemmas.lean#L119-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ConjLemmas.lean#L119-L119

import Definitions.hex_b2.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_IsThPKernelSigBase
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ed.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjLemmas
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

theorem Formalism.IndefR.Conj.labOf_embLL : labOf (D := D) D.what₂.embLL = baseLab D := by sorry
