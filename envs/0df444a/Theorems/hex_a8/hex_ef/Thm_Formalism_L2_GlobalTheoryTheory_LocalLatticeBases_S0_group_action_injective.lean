-- Prove2me | Theorems.hex_a8.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_group_action_injective
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.group_action_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:12:41.458555+00:00
-- url     : https://prove2.me/theorems/a8efe805-7751-536e-ba22-1c0bb4008b57
-- title:
--   S0: group action injective
-- statement:
--   The S0 construction uses the group action injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeRamifiedInducedPrimeField.lean#L615-L620
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeRamifiedInducedPrimeField.lean#L615-L620

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_e9.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeRamifiedInducedPrimeField
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable {D : D7} {u : D.what₂.Word}
open Classical Formalism.L2.Forms
variable (Tf : Forms0 D u) (hE : DiamondElementsExist Tf)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.group_action_injective (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) {g g' : ∀ v, t2sG D u v} {c : (D.mem u).C.cls 0}
    (h : t2sAc Tf hE g c = t2sAc Tf hE g' c) : g = g' := by sorry
