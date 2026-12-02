-- Prove2me | Theorems.hex_4f.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_dnDilLoc_of_V
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.dnDilLoc_of_V
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:23:47.061043+00:00
-- url     : https://prove2.me/theorems/4fbfe4bb-7078-52ed-8b39-210beb3f30a9
-- title:
--   Local Lattice Bases: dn Dil Loc of V
-- statement:
--   The Local Lattice Bases construction uses the dn Dil Loc of V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PDnDil.lean#L172-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PDnDil.lean#L172-L185

import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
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
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.dnDilLoc_of_V (Tf : FormsTied D u) (h : DnDilLocV Tf) : DnDilLoc Tf := by sorry
