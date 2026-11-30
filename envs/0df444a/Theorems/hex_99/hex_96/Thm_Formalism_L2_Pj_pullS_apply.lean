-- Prove2me | Theorems.hex_99.hex_96.Thm_Formalism_L2_Pj_pullS_apply
-- name    : Formalism.L2.Pj.pullS_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:57:51.460246+00:00
-- url     : https://prove2.me/theorems/99964780-104f-5365-b69c-035fb0e0e0a2
-- title:
--   Pj: pull S apply
-- statement:
--   The Pj construction uses the pull S apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PhiSetPullSub.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PhiSetPullSub.lean#L29-L31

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

theorem Formalism.L2.Pj.pullS_apply (cj : E → E) (e : Y ≃ₗ[𝓞 E] Y') (β : ModuliIntegralCharts.SymB cj Y') (a b : Y) :
    (pullS cj e β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a b = (β : Y' →ₗ[ℤ] Y' →ₗ[ℤ] ℝ) (e a) (e b) := by sorry
