-- Prove2me | Theorems.hex_c3.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_congruence_no_kernel_of_level_zero_identities
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.congruence_no_kernel_of_level_zero_identities
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:37.000817+00:00
-- url     : https://prove2.me/theorems/c3e6c34d-e43b-542f-bbed-37596cf429b2
-- title:
--   Local Lattice Bases: congruence no kernel of level zero identities
-- statement:
--   The Local Lattice Bases construction uses the congruence no kernel of level zero identities property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/CongruenceNoKernelOfLevelZeroIdentities.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/CongruenceNoKernelOfLevelZeroIdentities.lean#L65-L71

import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionExtendsFromClasses
import Definitions.hex_21.hex_26.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesRationalFormZero
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_3f.hex_fc.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfLevelZeroIdentities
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
variable (D : D7) (u : D.what₂.Word)
variable {D u}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.congruence_no_kernel_of_level_zero_identities
    (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → HidaSetting D u → admS D u →
      HeckeIntegralLevelZero D u ∧ DiamondCommutesLevelZero D u ∧ TraceDiamondInvariantLevelZero D u ∧ DUFormulaLevelZero D u ∧ SecondBranchInclusionLength D u) : CongruenceLatticeLengthBoundFamily := by sorry
