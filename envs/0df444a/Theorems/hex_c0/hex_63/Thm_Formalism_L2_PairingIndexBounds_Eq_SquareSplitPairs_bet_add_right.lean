-- Prove2me | Theorems.hex_c0.hex_63.Thm_Formalism_L2_PairingIndexBounds_Eq_SquareSplitPairs_bet_add_right
-- name    : Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.bet_add_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:08:36.968488+00:00
-- url     : https://prove2.me/theorems/c0633b30-6450-51a6-a2fd-c75f2f682933
-- title:
--   Square Split Pairs: bet add right
-- statement:
--   The Square Split Pairs construction uses the bet add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/SumThreeComm.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/SumThreeComm.lean#L56-L59

import Definitions.hex_7e.hex_97.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_HomLMulPres
import Definitions.hex_41.hex_c5.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_SumThreeComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs
open Formalism.MainNotions Formalism.L2.PairingIndexBounds.Eq Formalism.L2.Th1.H
variable {D : D7}
variable (D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (N N' : ℕ)
variable {D cc δ N N'}

theorem Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.bet_add_right (x y y' : TaylorLogMetric.VC D N N') :
    bet D cc δ N N' x (y + y') = bet D cc δ N N' x y + bet D cc δ N N' x y' := by sorry
