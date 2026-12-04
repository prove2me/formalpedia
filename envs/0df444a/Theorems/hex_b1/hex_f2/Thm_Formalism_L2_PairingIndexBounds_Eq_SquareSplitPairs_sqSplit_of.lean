-- Prove2me | Theorems.hex_b1.hex_f2.Thm_Formalism_L2_PairingIndexBounds_Eq_SquareSplitPairs_sqSplit_of
-- name    : Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.sqSplit_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:27:19.411318+00:00
-- url     : https://prove2.me/theorems/b1f20e2c-c0b0-566b-912e-5b25b32b2ad8
-- title:
--   Square Split Pairs: sq Split of
-- statement:
--   The Square Split Pairs construction uses the sq Split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/SqSplitOf.lean#L19-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/SqSplitOf.lean#L19-L137

import Definitions.hex_9c.hex_13.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_ExistsNOne
import Definitions.hex_bd.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_SqSplitOf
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
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.sqSplit_of (B : Ker.Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0)
    (hP : SplitPair D) : Sq.SqSplit B := by sorry
