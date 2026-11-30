-- Prove2me | Theorems.hex_b7.hex_18.Thm_Formalism_L2_Pj_span_piOf
-- name    : Formalism.L2.Pj.span_piOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:15:19.384055+00:00
-- url     : https://prove2.me/theorems/b71842fc-c398-5a5f-b4fc-aeaa244701e8
-- title:
--   Pj: span pi Of
-- statement:
--   The Pj construction uses the span pi Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L196-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L196-L213

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {D : D7}

theorem Formalism.L2.Pj.span_piOf (T : Core D) (h : LawsM T) (EX : ErrX D) (i : Fin 2) :
    Ideal.span {piOf T EX i} = halfI T i := by sorry
