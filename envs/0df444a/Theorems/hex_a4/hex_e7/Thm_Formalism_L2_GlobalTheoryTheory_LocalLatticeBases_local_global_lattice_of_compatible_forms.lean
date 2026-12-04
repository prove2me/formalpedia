-- Prove2me | Theorems.hex_a4.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_global_lattice_of_compatible_forms
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_global_lattice_of_compatible_forms
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:11:40.518872+00:00
-- url     : https://prove2.me/theorems/a4e7adbe-e03e-59e7-ac9f-1a555e98a7b3
-- title:
--   Local Lattice Bases: local global lattice of compatible forms
-- statement:
--   The Local Lattice Bases construction uses the local global lattice of compatible forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocInd.lean#L145-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocInd.lean#L145-L145

import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField Classical
open scoped Matrix
variable (D : D7)
variable (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_global_lattice_of_compatible_forms (Tt : FormsTied D u) : BwLocGlob D u Tt := by sorry
