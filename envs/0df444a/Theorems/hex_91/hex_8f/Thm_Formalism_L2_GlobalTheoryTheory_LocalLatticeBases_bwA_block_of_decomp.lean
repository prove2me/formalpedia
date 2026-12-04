-- Prove2me | Theorems.hex_91.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_block_of_decomp
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_block_of_decomp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:09:54.384258+00:00
-- url     : https://prove2.me/theorems/918f7308-7211-5e8c-ba47-ebb1ad38692d
-- title:
--   Local Lattice Bases: bw A block of decomp
-- statement:
--   The Local Lattice Bases construction uses the bw A block of decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LatticeInclusionOfDecompGlob.lean#L91-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LatticeInclusionOfDecompGlob.lean#L91-L104

import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_block_of_decomp (Tt : FormsTied D u) (h : BwDecomp D u Tt) : BwBlock D u Tt := by sorry
