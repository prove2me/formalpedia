-- Prove2me | Theorems.hex_62.hex_81.Thm_UpperTheory_V_KH_torsStep
-- name    : UpperTheory.V.KH.torsStep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:19:45.724956+00:00
-- url     : https://prove2.me/theorems/62815191-0721-4997-8954-f693b6cfd516
-- title:
--   KH: tors Step
-- statement:
--   The KH construction uses the tors Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/TorsStep.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/TorsStep.lean#L6-L9

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_78.hex_cf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TorsStep
import Definitions.hex_4a.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsStep
import Theorems.hex_96.hex_f0.Thm_UpperTheory_Reformulated_B_Qf15_torsStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH

theorem UpperTheory.V.KH.torsStep :
    ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C)
      (a c : ℕ), Function.Exact f g → CardLe A a → TorsLe C c → TorsLe B (a * c) := by sorry
