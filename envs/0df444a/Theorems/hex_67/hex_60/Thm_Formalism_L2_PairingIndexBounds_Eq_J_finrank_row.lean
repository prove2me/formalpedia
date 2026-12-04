-- Prove2me | Theorems.hex_67.hex_60.Thm_Formalism_L2_PairingIndexBounds_Eq_J_finrank_row
-- name    : Formalism.L2.PairingIndexBounds.Eq.J.finrank_row
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T18:16:52.582456+00:00
-- url     : https://prove2.me/theorems/67601a7a-7522-54e2-b50a-bda423211561
-- title:
--   J: finrank row
-- statement:
--   The J construction uses the finrank row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/FinrankRow.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/FinrankRow.lean#L109-L110

import Definitions.hex_c8.hex_d6.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MemStandardThetaLatticeIffAdelicIdeal
import Definitions.hex_ec.hex_10.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_PullMulRight
import Definitions.hex_3d.hex_83.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_FinrankRow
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.PairingIndexBounds.Eq.J.finrank_row (N : ℕ) : Module.finrank ℂ (TaylorLogMetric.VC D N 1) = Fintype.card D.what₂.Tau * N := by sorry
