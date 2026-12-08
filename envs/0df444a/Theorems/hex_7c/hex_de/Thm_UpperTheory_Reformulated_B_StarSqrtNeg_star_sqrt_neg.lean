-- Prove2me | Theorems.hex_7c.hex_de.Thm_UpperTheory_Reformulated_B_StarSqrtNeg_star_sqrt_neg
-- name    : UpperTheory.Reformulated.B.StarSqrtNeg.star_sqrt_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:21:47.909738+00:00
-- url     : https://prove2.me/theorems/7cde4c62-6c1c-5080-aec1-5ac156b897c4
-- title:
--   Star Sqrt Neg: star sqrt neg
-- statement:
--   The Star Sqrt Neg construction uses the star sqrt neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/StarSqrtNeg.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/StarSqrtNeg.lean#L22-L38

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_d9.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StarSqrtNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem UpperTheory.Reformulated.B.StarSqrtNeg.star_sqrt_neg :
    ∀ {D : Formalism.L2.Ker.Car} (x : D.host.E) (n : ℕ),
    (0 : ℕ) < n →
      x ^ (2 : ℕ) = -(↑n : D.host.E) →
        Star.star x =
          -x := by sorry
