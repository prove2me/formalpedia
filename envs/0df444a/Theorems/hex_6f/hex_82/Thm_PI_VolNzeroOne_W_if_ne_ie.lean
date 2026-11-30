-- Prove2me | Theorems.hex_6f.hex_82.Thm_PI_VolNzeroOne_W_if_ne_ie
-- name    : PI.VolNzeroOne.W.if_ne_ie
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:48:34.444686+00:00
-- url     : https://prove2.me/theorems/6f823d88-0bd8-4865-9720-968836e6fc8e
-- title:
--   W: if ne ie
-- statement:
--   The W construction uses the if ne ie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NilpotentVolumeOne/LinearIndependentFrameWithNormal.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NilpotentVolumeOne/LinearIndependentFrameWithNormal.lean#L77-L82

import Mathlib
import Definitions.hex_a2.hex_42.Def_Formalism_PeriodIntegrals_VolNzeroOne
import Definitions.hex_df.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NilpotentVolumeOne_LinearIndependentFrameWithNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolNzeroOne PI.VolNzeroOne.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem PI.VolNzeroOne.W.if_ne_ie {r : ℕ} (a b : Fin r) :
    (Fin.natAdd (r + 1) a : Fin (r + 1 + r)) ≠ Fin.castAdd r (Fin.castSucc b) := by sorry
