-- Prove2me | Theorems.hex_67.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_congruence_no_kernel_family_minimal
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.congruence_no_kernel_family_minimal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:49:21.809457+00:00
-- url     : https://prove2.me/theorems/67fccfdc-27bb-5574-94a8-c0952f7ecec8
-- title:
--   Local Lattice Bases: congruence no kernel family minimal
-- statement:
--   The Local Lattice Bases construction uses the congruence no kernel family minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/CongruenceNoKernelOfHeckeRamified.lean#L160-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/CongruenceNoKernelOfHeckeRamified.lean#L160-L164

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts
variable (D : D7) (u : D.what₂.Word)
variable {D u}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.congruence_no_kernel_family_minimal
    (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → HidaSetting D u → admS D u →
      HeckeIntegralLevelZero D u ∧ HeckeRamifiedLevelZero D u ∧ SecondBranchInclusionLength D u) : CongruenceLatticeLengthBoundFamily := by sorry
