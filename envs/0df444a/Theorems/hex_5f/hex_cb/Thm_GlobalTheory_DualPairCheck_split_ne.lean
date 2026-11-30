-- Prove2me | Theorems.hex_5f.hex_cb.Thm_GlobalTheory_DualPairCheck_split_ne
-- name    : GlobalTheory.DualPairCheck.split_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:56:47.869579+00:00
-- url     : https://prove2.me/theorems/5fcb3c2e-8d3e-5fb8-92bc-e018be4dc067
-- title:
--   Dual Pair Check: split ne
-- statement:
--   The Dual Pair Check construction uses the split ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/StarPurelyImaginaryEqNeg.lean#L103-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/StarPurelyImaginaryEqNeg.lean#L103-L115

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualPairCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.DualPairCheck.split_ne (e : Formalism.L2.Theta.AE D) (he : IsSplitIdem D e) : cA D e ≠ e := by sorry
