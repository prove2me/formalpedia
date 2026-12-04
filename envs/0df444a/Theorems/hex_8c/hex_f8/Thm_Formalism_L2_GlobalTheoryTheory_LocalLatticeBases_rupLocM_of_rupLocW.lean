-- Prove2me | Theorems.hex_8c.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rupLocM_of_rupLocW
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rupLocM_of_rupLocW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:39.843664+00:00
-- url     : https://prove2.me/theorems/8cf81c07-c28b-5dea-8d5e-6dd4e2cdec46
-- title:
--   Local Lattice Bases: rup Loc M of rup Loc W
-- statement:
--   The Local Lattice Bases construction uses the rup Loc M of rup Loc W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocW.lean#L282-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocW.lean#L282-L282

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rupLocM_of_rupLocW (Tf : FormsTied D u) (h : RUpLocW Tf) : RUpLocM Tf := by sorry
