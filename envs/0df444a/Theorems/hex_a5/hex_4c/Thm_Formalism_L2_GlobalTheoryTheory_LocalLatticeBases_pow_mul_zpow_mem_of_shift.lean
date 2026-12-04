-- Prove2me | Theorems.hex_a5.hex_4c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_pow_mul_zpow_mem_of_shift
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.pow_mul_zpow_mem_of_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:19:22.622243+00:00
-- url     : https://prove2.me/theorems/a54c2099-52ff-5d6a-9aba-ba55b1704cac
-- title:
--   Local Lattice Bases: pow mul zpow mem of shift
-- statement:
--   The Local Lattice Bases construction uses the pow mul zpow mem of shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PowSmulLatticeLeWeightLatticeTop.lean#L98-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PowSmulLatticeLeWeightLatticeTop.lean#L98-L107

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
variable {O : Subring ℂ} {r : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.pow_mul_zpow_mem_of_shift (T : ℕ) (p : ℂ) (hpO : p ∈ O) (hTp : (T : ℂ) * p⁻¹ ∈ O) (n : ℕ) (s : ℤ)
    (hns : 0 ≤ (n : ℤ) + s) : (T : ℂ) ^ n * p ^ s ∈ O := by sorry
