-- Prove2me | Theorems.hex_4c.hex_df.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weight_lattice_inclusions
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weight_lattice_inclusions
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:18:09.764859+00:00
-- url     : https://prove2.me/theorems/4cdfbd63-5c77-56eb-898d-68cdb8214791
-- title:
--   Local Lattice Bases: weight lattice inclusions
-- statement:
--   The Local Lattice Bases construction uses the weight lattice inclusions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PowSmulLatticeLeWeightLatticeTop.lean#L304-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PowSmulLatticeLeWeightLatticeTop.lean#L304-L305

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
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weight_lattice_inclusions (Tt : FormsTied D u) : WeightLatticeInclusions D u := by sorry
