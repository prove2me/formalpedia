-- Prove2me | Theorems.hex_8c.hex_d2.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_lowering_local_v_of_local_w
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.lowering_local_v_of_local_w
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:20:48.088155+00:00
-- url     : https://prove2.me/theorems/8cd2a63f-6d47-5fe8-b147-4cecc775cffe
-- title:
--   Local Lattice Bases: lowering local v of local w
-- statement:
--   The Local Lattice Bases construction uses the lowering local v of local w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocW.lean#L274-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocW.lean#L274-L280

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_81.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocW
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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.lowering_local_v_of_local_w (Tf : FormsTied D u) (h : RDnLocW Tf) : RDnLocV Tf := by sorry
