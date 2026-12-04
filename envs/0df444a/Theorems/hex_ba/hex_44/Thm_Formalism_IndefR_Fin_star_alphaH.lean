-- Prove2me | Theorems.hex_ba.hex_44.Thm_Formalism_IndefR_Fin_star_alphaH
-- name    : Formalism.IndefR.Fin.star_alphaH
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:18:22.007592+00:00
-- url     : https://prove2.me/theorems/ba4445cd-cce1-51ac-aa6e-0cc6c76f0816
-- title:
--   Fin: star alpha H
-- statement:
--   The Fin construction uses the star alpha H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/TwoSplit.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/TwoSplit.lean#L33-L39

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_0e.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks}

theorem Formalism.IndefR.Fin.star_alphaH (H : Host R) : (letI := H.cmStar; star (alphaH H)) = 1 - alphaH H := by sorry
