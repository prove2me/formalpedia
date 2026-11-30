-- Prove2me | Theorems.hex_8d.hex_9c.Thm_GlobalTheory_FinGL_WhCutInd_sort_mem_iff
-- name    : GlobalTheory.FinGL.WhCutInd.sort_mem_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:14:26.601473+00:00
-- url     : https://prove2.me/theorems/8d9cb0d3-4293-5912-a3fd-f09598626021
-- title:
--   Wh Cut Ind: sort mem iff
-- statement:
--   The Wh Cut Ind construction uses the sort mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerateWhittakerDimParabolicInductionCuspidal.lean#L115-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerateWhittakerDimParabolicInductionCuspidal.lean#L115-L129

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenCoindMackeyDoubleCosetsStatement
import Definitions.hex_f1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenEqBotOfRootInUnipotentRadicalStatement
import Definitions.hex_e6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenEqBotOfBlockCutCuspidalStatement
import Definitions.hex_3a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenSortingPermEqLeviWhittakerStatement
import Definitions.hex_f4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerateWhittakerDimParabolicInductionCuspidal
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1c.hex_6a.Thm_GlobalTheory_FinGL_MackeyCosets_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.WhCutInd
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.WhCutInd.sort_mem_iff (b : Fin r → ℕ) (J : Finset ℕ) (a : Fin r) :
    b (Tuple.sort (key b J) a) ∈ J ↔ a.val < (Finset.univ.filter fun i => b i ∈ J).card := by sorry
