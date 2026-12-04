-- Prove2me | Theorems.hex_97.hex_de.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_pow_mul_zpow_mem_of_shift
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.pow_mul_zpow_mem_of_shift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:00:51.393305+00:00
-- url     : https://prove2.me/theorems/97de420a-a560-510e-a75d-2dca6e7d1768
-- title:
--   S0: pow mul zpow mem of shift
-- statement:
--   The S0 construction uses the pow mul zpow mem of shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PowSmulLatticeLeWeightLatticeTop.lean#L100-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PowSmulLatticeLeWeightLatticeTop.lean#L100-L109

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_88.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PowSmulLatticeLeWeightLatticeTop
import Theorems.hex_a5.hex_4c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_pow_mul_zpow_mem_of_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions NumberField
variable {O : Subring ℂ} {r : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.pow_mul_zpow_mem_of_shift (T : ℕ) (p : ℂ) (hpO : p ∈ O) (hTp : (T : ℂ) * p⁻¹ ∈ O) (n : ℕ) (s : ℤ)
    (hns : 0 ≤ (n : ℤ) + s) : (T : ℂ) ^ n * p ^ s ∈ O := by sorry
