-- Prove2me | Theorems.hex_52.hex_2e.Thm_LeanNeuro_Neurons_Leaky_abs_run_sub_run
-- name    : LeanNeuro.Neurons.Leaky.abs_run_sub_run
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:42:16.261416+00:00
-- url     : https://prove2.me/theorems/522eff03-bc5e-5c68-b1e4-6ac3ee69336c
-- title:
--   Exact finite-horizon voltage error in the passive leaky recurrence
-- statement:
--   Let $0\le a\le1$ and update voltage by $v\mapsto av+(1-a)u$ for a drive $u$. For two initial voltages $v_0,w_0$ and the same finite sequence of $n$ drives, show
--
--   $$|v_n-w_n|=a^n|v_0-w_0|.$$
--
--   The domain is a linearly ordered commutative ring with strict multiplicative order compatibility. The identity includes zero inputs and $a=1$ and applies only to the passive recurrence, not threshold and reset.
-- source:
--   https://github.com/yasufumi-nakata/LeanNeuro/blob/aad22db00bf62187b5485c3b6ce523c950db1301/LeanNeuro/Neurons/Leaky.lean#L131-L133

import Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels

namespace LeanNeuro.Neurons.Leaky
open LeanNeuro.Neurons
variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

theorem abs_run_sub_run (p : LeakyParams α) (voltage other : α) (inputs : List α) :
    |run p voltage inputs - run p other inputs| =
      p.decay ^ inputs.length * |voltage - other| := by sorry
end LeanNeuro.Neurons.Leaky
