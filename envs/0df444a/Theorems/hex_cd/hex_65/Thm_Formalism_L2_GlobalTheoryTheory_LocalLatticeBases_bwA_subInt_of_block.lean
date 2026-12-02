-- Prove2me | Theorems.hex_cd.hex_65.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_subInt_of_block
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_subInt_of_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:22:30.256953+00:00
-- url     : https://prove2.me/theorems/cd65c1c5-6356-5436-bf2c-53c88a92c74a
-- title:
--   Local Lattice Bases: bw A sub Int of block
-- statement:
--   The Local Lattice Bases construction uses the bw A sub Int of block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LatticeInclusionOfDecompGlob.lean#L53-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LatticeInclusionOfDecompGlob.lean#L53-L72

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_subInt_of_block (Tt : FormsTied D u) (h : BwBlock D u Tt) : BwSubInt D u Tt := by sorry
