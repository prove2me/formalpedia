-- Prove2me | Theorems.hex_d8.hex_15.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_elementary_product_of_column_reduction
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.elementary_product_of_column_reduction
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:00:28.279685+00:00
-- url     : https://prove2.me/theorems/d8156a2d-66ed-50a3-8b43-d36226e497bc
-- title:
--   S0: elementary product of column reduction
-- statement:
--   The S0 construction uses the elementary product of column reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PowSmulLatticeLeWeightLatticeTop.lean#L31-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PowSmulLatticeLeWeightLatticeTop.lean#L31-L98

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_88.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PowSmulLatticeLeWeightLatticeTop
import Theorems.hex_e8.hex_ac.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_elementary_product_of_column_reduction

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.elementary_product_of_column_reduction (hL : bwD_Loc O) (N M : Matrix (Fin r) (Fin r) ℂ)
    (hM : bwD_Int O M) (hNM : N * M = 1)
    (j : Fin r) (av : Fin r → ℂ) (hav : ∀ k, av k ∈ O)
    (hcol : ∀ k, k ≠ j → ∀ a, N a k - N a j * av k ∈ O) : M ∈ bwA_EO O r := by sorry
