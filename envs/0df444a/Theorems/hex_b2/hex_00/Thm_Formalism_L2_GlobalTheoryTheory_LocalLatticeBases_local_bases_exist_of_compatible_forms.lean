-- Prove2me | Theorems.hex_b2.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_bases_exist_of_compatible_forms
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_bases_exist_of_compatible_forms
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:48:39.842767+00:00
-- url     : https://prove2.me/theorems/b200351c-0b1c-568b-bde9-d843bf36ce27
-- title:
--   Local Lattice Bases: local bases exist of compatible forms
-- statement:
--   The Local Lattice Bases construction uses the local bases exist of compatible forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocBases.lean#L60-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocBases.lean#L60-L85

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB NumberField Classical
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_bases_exist_of_compatible_forms (Tt : FormsTied D u) : BwLocBases D u Tt := by sorry
