-- Prove2me | Theorems.hex_d3.hex_3f.Thm_Formalism_L2_Pj_pullS_symm
-- name    : Formalism.L2.Pj.pullS_symm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:04:39.801316+00:00
-- url     : https://prove2.me/theorems/d33f0cf4-e9c4-4f4e-be71-548a72b48b31
-- title:
--   Pj: pull S symm
-- statement:
--   The Pj construction uses the pull S symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PhiSetPullSub.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PhiSetPullSub.lean#L33-L35

import Definitions.hex_48.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_ResChPrime
import Definitions.hex_89.hex_0a.Def_Formalism_LocalToGlobal_ProjectiveLattices_PhiSetPullSub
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
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {E : Type} [Field E] [NumberField E] {Y Y' : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
  [AddCommGroup Y'] [Module (𝓞 E) Y']

theorem Formalism.L2.Pj.pullS_symm (cj : E → E) (e : Y ≃ₗ[𝓞 E] Y') (β : ModuliIntegralCharts.SymB cj Y') :
    pullS cj e.symm (pullS cj e β) = β := by sorry
