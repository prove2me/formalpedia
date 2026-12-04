-- Prove2me | Theorems.hex_98.hex_1b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwLocGlob_of_ind
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwLocGlob_of_ind
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:46:40.709508+00:00
-- url     : https://prove2.me/theorems/981b5151-96fa-569c-bb30-0436f449529a
-- title:
--   Local Lattice Bases: bw Loc Glob of ind
-- statement:
--   The Local Lattice Bases construction uses the bw Loc Glob of ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGlob.lean#L71-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGlob.lean#L71-L109

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField Classical IsDedekindDomain
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwLocGlob_of_ind (Tt : FormsTied D u) (hI : BwBasisInd D u Tt) : BwLocGlob D u Tt := by sorry
