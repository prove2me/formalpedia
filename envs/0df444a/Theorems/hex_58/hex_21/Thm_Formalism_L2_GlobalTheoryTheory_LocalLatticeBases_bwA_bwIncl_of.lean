-- Prove2me | Theorems.hex_58.hex_21.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_bwIncl_of
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_bwIncl_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:22:26.624338+00:00
-- url     : https://prove2.me/theorems/5821d838-11f6-57a3-b9e2-c14e6fa15b9a
-- title:
--   Local Lattice Bases: bw A bw Incl of
-- statement:
--   The Local Lattice Bases construction uses the bw A bw Incl of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LatticeInclusionOfSubIntegral.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LatticeInclusionOfSubIntegral.lean#L48-L58

import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_bwIncl_of (Tt : FormsTied D u) (h1 : BwLocBases D u Tt) (h2 : BwSubInt D u Tt)
    (h3 : BwLocGlob D u Tt) : BwIncl D u := by sorry
