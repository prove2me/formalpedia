-- Prove2me | Theorems.hex_9d.hex_f3.Thm_Formalism_L2_Pj_bar_or_piG_mem
-- name    : Formalism.L2.Pj.bar_or_piG_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:49:34.095982+00:00
-- url     : https://prove2.me/theorems/9df31a5a-7b91-5da5-89e0-840a0ccbfe38
-- title:
--   Pj: bar or pi G mem
-- statement:
--   The Pj construction uses the bar or pi G mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L139-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L139-L159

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

theorem Formalism.L2.Pj.bar_or_piG_mem (T : Core D) (h : LawsM T) (EX : ErrX D) (i : Fin 2) :
    barE D (EX.piG i) ∈ halfI T i ∨ EX.piG i ∈ halfI T i := by sorry
