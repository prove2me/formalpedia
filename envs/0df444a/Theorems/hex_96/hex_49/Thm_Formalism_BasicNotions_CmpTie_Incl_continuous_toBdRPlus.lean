-- Prove2me | Theorems.hex_96.hex_49.Thm_Formalism_BasicNotions_CmpTie_Incl_continuous_toBdRPlus
-- name    : Formalism.BasicNotions.CmpTie.Incl.continuous_toBdRPlus
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:31:55.918363+00:00
-- url     : https://prove2.me/theorems/9649a9e3-fc39-5361-988c-f56b31e417a9
-- title:
--   Incl: continuous to Bd RPlus
-- statement:
--   The Incl construction uses the continuous to Bd RPlus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ContinuousToBdRPlus.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ContinuousToBdRPlus.lean#L24-L32

import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_b5.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Topology
import Definitions.hex_40.hex_1d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ContinuousToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
open Reformulated.AutPerF Ideal
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R] [IsDomain R] [ValuationRing R] [CharZero R]
  [IsAlgClosed (FractionRing R)]

theorem Formalism.BasicNotions.CmpTie.Incl.continuous_toBdRPlus : Continuous (Acris.toBdRPlus p R) := by sorry
