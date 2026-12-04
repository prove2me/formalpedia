-- Prove2me | Theorems.hex_85.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_GP_crit
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP.crit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:01:41.914526+00:00
-- url     : https://prove2.me/theorems/850c8a31-066b-5636-987b-d4993512c3ec
-- title:
--   GP: crit
-- statement:
--   The GP construction uses the crit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L75-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L75-L120

import Mathlib
import Definitions.hex_21.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PUnitBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.FrobeniusOrbits Classical
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP.crit (p : ℕ) (hp : p.Prime) (hpd : ¬ p ∣ D.host.d) (t : D.host.K) (ht : t ∈ OO D)
    (h1 : ∃ k : ℤ, t + G0.cK D t = (p : D.host.K) * k)
    (h2 : ∃ k : ℤ, ((AR.om D : 𝓞 D.host.K) : D.host.K) * t + G0.cK D (((AR.om D : 𝓞 D.host.K) : D.host.K) * t)
      = (p : D.host.K) * k) : ∃ t' ∈ OO D, t = (p : D.host.K) * t' := by sorry
