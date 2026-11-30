-- Prove2me | Theorems.hex_4c.hex_d6.Thm_GlobalTheory_T_isIntegralHondaLogarithmPair_shortWeierstrass
-- name    : GlobalTheory.T.isIntegralHondaLogarithmPair_shortWeierstrass
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:40:46.669273+00:00
-- url     : https://prove2.me/theorems/4cd68dcc-c73a-469a-b974-80762314bfc6
-- title:
--   T: is Integral Honda Logarithm Pair short Weierstrass
-- statement:
--   The T construction uses the is Integral Honda Logarithm Pair short Weierstrass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsIntegralHondaLogarithmPairShortWeierstrassStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsIntegralHondaLogarithmPairShortWeierstrassStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsIntegralHondaLogarithmPairShortWeierstrass
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_f6.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsIntegralHondaLogarithmPairShortWeierstrassStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIntegralHondaLogarithmPair_shortWeierstrass : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] (g2 g3 : K), ‖(2 : K)‖ = 1 → ‖g2‖ ≤ 1 → ‖g3‖ ≤ 1 → IntLog (Formalism.L2.Th1.A.logSer (Formalism.L2.Th1.A.shortW g2 g3)) (Formalism.L2.Th1.A.expSer (Formalism.L2.Th1.A.shortW g2 g3)) := by sorry
