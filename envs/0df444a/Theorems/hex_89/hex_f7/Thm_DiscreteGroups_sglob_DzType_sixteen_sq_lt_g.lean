-- Prove2me | Theorems.hex_89.hex_f7.Thm_DiscreteGroups_sglob_DzType_sixteen_sq_lt_g
-- name    : DiscreteGroups.sglob.DzType.sixteen_sq_lt_g
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:07:37.125983+00:00
-- url     : https://prove2.me/theorems/89f7f2a5-fbf0-5ffa-8207-d7a8249b60dc
-- title:
--   Dz Type: sixteen sq lt g
-- statement:
--   The Dz Type construction uses the sixteen sq lt g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRankBound.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRankBound.lean#L7-L8

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_25.hex_76.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRankBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType

theorem DiscreteGroups.sglob.DzType.sixteen_sq_lt_g (D : Formalism.BasicNotions.D7) (k : Fin 2) : 16 * D.R.r ^ 2 < D.host.g k := by sorry
