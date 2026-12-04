-- Prove2me | Theorems.hex_60.hex_f0.Thm_GlobalTheory_RealLift_SteepHarm_casK_addRoot_rl
-- name    : GlobalTheory.RealLift.SteepHarm.casK_addRoot_rl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:49:53.307364+00:00
-- url     : https://prove2.me/theorems/60f0f179-a933-538f-9d1a-579528ca1982
-- title:
--   Steep Harm: cas K add Root rl
-- statement:
--   The Steep Harm construction uses the cas K add Root rl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L372-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L372-L383

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.SteepHarm
open GlobalTheory.RealLift

theorem GlobalTheory.RealLift.SteepHarm.casK_addRoot_rl {R S : ℕ} (μ : Ix R S → ℚ) (i : Fin R) (j : Fin S) :
    casK (addRoot μ (.inr j) (.inl i)) = casK μ + 2 * (μ (.inr j) - μ (.inl i)) + 2 +
      ((S : ℚ) - 1 - 2 * (j : ℕ)) - ((R : ℚ) - 1 - 2 * (i : ℕ)) := by sorry
