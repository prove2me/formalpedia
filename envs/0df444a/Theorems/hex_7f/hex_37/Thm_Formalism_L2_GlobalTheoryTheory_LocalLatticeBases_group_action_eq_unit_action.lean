-- Prove2me | Theorems.hex_7f.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_group_action_eq_unit_action
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.group_action_eq_unit_action
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:00:27.577967+00:00
-- url     : https://prove2.me/theorems/7f37f75d-a59c-5354-883c-72369995a548
-- title:
--   Local Lattice Bases: group action eq unit action
-- statement:
--   The Local Lattice Bases construction uses the group action eq unit action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/SlopeRamifiedInducedPrimeField.lean#L507-L518
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/SlopeRamifiedInducedPrimeField.lean#L507-L518

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_ba.hex_c2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeRamifiedInducedPrimeField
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable {D : D7} {u : D.what₂.Word}
open Classical Formalism.L2.Forms

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.group_action_eq_unit_action [Fact (D.mem u).A.T.Prime] (Tf : FormsTied D u) (hE : DiamondElementsExist Tf) (g : ∀ v, t2sG D u v) :
    ∀ c, t2sAc Tf hE g c = t2xAc Tf hE (t2sPc g) c := by sorry
