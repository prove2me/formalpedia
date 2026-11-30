-- Prove2me | Theorems.hex_7a.hex_c0.Thm_P2M_Formalism_L2_Pj_piG_ne_zero__9a2070bee268
-- name    : P2M_Formalism_L2_Pj_piG_ne_zero__9a2070bee268
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:56:32.931928+00:00
-- url     : https://prove2.me/theorems/7ac01a3e-b90a-5a90-8a76-910ff88ac9e1
-- title:
--   P2 M Formalism L2 Pj pi G ne zero  9a2070bee268: P2 M Formalism L2 Pj pi G ne zero  9a2070bee268
-- statement:
--   The P2 M Formalism L2 Pj pi G ne zero  9a2070bee268 construction uses the P2 M Formalism L2 Pj pi G ne zero  9a2070bee268 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L96-L100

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

theorem P2M_Formalism_L2_Pj_piG_ne_zero__9a2070bee268 (EX : ErrX D) (i : Fin 2) : ((EX.piG i : 𝓞 D.host.E) : D.host.E) ≠ 0 := by sorry

alias «Formalism».«L2».«Pj».«piG_ne_zero'» := P2M_Formalism_L2_Pj_piG_ne_zero__9a2070bee268
