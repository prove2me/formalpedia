-- Prove2me | Theorems.hex_9d.hex_b5.Thm_P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_group_acts_freely_classes__dfa996fd77cb
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_group_acts_freely_classes__dfa996fd77cb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:43.852873+00:00
-- url     : https://prove2.me/theorems/9db596fe-c1c6-500b-a20c-03b8e72ae894
-- title:
--   P2 M Formalism L2 Global Theory Theory Local Lattice Bases group acts freely classes  dfa996fd77cb: P2 M Formalism L2 Global Theory Theory Local Lattice Bases group acts freely classes  dfa996fd77cb
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Local Lattice Bases group acts freely classes  dfa996fd77cb construction uses the P2 M Formalism L2 Global Theory Theory Local Lattice Bases group acts freely classes  dfa996fd77cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/SlopeRamifiedInducedPrimeField.lean#L520-L524
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/SlopeRamifiedInducedPrimeField.lean#L520-L524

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

theorem P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_group_acts_freely_classes__dfa996fd77cb (Tf : FormsTied D u) (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (hE : DiamondElementsExist Tf) (g : ∀ v, t2sG D u v)
    (c : (D.mem u).C.cls 0) (h : t2sAc Tf hE g c = c) : g = 1 := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«LocalLatticeBases».«group_acts_freely_classes'» := P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_group_acts_freely_classes__dfa996fd77cb
