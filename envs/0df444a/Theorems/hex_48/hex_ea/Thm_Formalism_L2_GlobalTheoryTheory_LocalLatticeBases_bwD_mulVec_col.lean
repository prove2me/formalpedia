-- Prove2me | Theorems.hex_48.hex_ea.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_mulVec_col
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_mulVec_col
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:01:05.476464+00:00
-- url     : https://prove2.me/theorems/48eadb56-3fd7-54bf-9073-5b599e2740ce
-- title:
--   Local Lattice Bases: bw D mul Vec col
-- statement:
--   The Local Lattice Bases construction uses the bw D mul Vec col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L387-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L387-L388

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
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
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_mulVec_col {n : ℕ} (A B : Matrix (Fin n) (Fin n) D.host.E) (a k : Fin n) :
    (A *ᵥ fun r => B r k) a = (A * B) a k := by sorry
