-- Prove2me | Theorems.hex_64.hex_34.Thm_Formalism_L2_Pj_algebraMap_toOK
-- name    : Formalism.L2.Pj.algebraMap_toOK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:49:45.667703+00:00
-- url     : https://prove2.me/theorems/6434a1ff-101e-5ee5-a088-d5e19422d02d
-- title:
--   Pj: algebra Map to OK
-- statement:
--   The Pj construction uses the algebra Map to OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L125-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L125-L130

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.Pj.algebraMap_toOK (x : 𝓞 D.host.E) (hx : (x : D.host.E) ∈ D.host.K) :
    algebraMap (𝓞 D.host.K) (𝓞 D.host.E) (toOK x hx) = x := by sorry
