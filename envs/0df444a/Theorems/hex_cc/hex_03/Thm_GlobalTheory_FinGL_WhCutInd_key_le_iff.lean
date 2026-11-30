-- Prove2me | Theorems.hex_cc.hex_03.Thm_GlobalTheory_FinGL_WhCutInd_key_le_iff
-- name    : GlobalTheory.FinGL.WhCutInd.key_le_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T10:11:12.849289+00:00
-- url     : https://prove2.me/theorems/cc031bcb-6f6f-4694-b931-f5c5ef7f93ac
-- title:
--   Wh Cut Ind: key le iff
-- statement:
--   The Wh Cut Ind construction uses the key le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerateWhittakerDimParabolicInductionCuspidal.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerateWhittakerDimParabolicInductionCuspidal.lean#L101-L105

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

theorem GlobalTheory.FinGL.WhCutInd.key_le_iff (b : Fin r → ℕ) (J : Finset ℕ) (i k : Fin r) :
    key b J i ≤ key b J k ↔ (b i ∈ J ∧ b k ∉ J) ∨ ((b i ∈ J ↔ b k ∈ J) ∧ b k ≤ b i) := by sorry
