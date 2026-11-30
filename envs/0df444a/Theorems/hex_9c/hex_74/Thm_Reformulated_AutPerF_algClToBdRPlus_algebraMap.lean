-- Prove2me | Theorems.hex_9c.hex_74.Thm_Reformulated_AutPerF_algClToBdRPlus_algebraMap
-- name    : Reformulated.AutPerF.algClToBdRPlus_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:09:30.275325+00:00
-- url     : https://prove2.me/theorems/9c74ce7a-58b0-44f7-ad18-d43ddb048ae0
-- title:
--   Aut Per F: alg Cl To Bd RPlus algebra Map
-- statement:
--   The Aut Per F construction uses the alg Cl To Bd RPlus algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/PadicField.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/PadicField.lean#L115-L118

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f0.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Residue
import Definitions.hex_b8.hex_8b.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Coefficients
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u
variable (p : ℕ) [Fact p.Prime]
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [Fact (‖(p : K)‖ < 1)]
  [IsDiscreteValuationRing (unitBall K)] [CharP (ResK K) p] [PerfectRing (ResK K) p]

theorem Reformulated.AutPerF.algClToBdRPlus_algebraMap (a : KZero p K) :
    algClToBdRPlus p K (algebraMap _ _ a) =
      algebraMap _ _ (AinfInv.liftFracWitt p (wittToOCK p K) a) := by sorry
