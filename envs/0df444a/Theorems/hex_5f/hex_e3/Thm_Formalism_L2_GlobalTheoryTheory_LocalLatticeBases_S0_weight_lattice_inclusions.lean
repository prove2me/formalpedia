-- Prove2me | Theorems.hex_5f.hex_e3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_weight_lattice_inclusions
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.weight_lattice_inclusions
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:00:01.231809+00:00
-- url     : https://prove2.me/theorems/5fe3edb9-8415-56ab-89cf-7111a2a051f4
-- title:
--   S0: weight lattice inclusions
-- statement:
--   The S0 construction uses the weight lattice inclusions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PowSmulLatticeLeWeightLatticeTop.lean#L328-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PowSmulLatticeLeWeightLatticeTop.lean#L328-L329

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_88.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PowSmulLatticeLeWeightLatticeTop
import Theorems.hex_4c.hex_df.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weight_lattice_inclusions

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
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.weight_lattice_inclusions (Tt : Forms0 D u) : WeightLatticeInclusions D u := by sorry
