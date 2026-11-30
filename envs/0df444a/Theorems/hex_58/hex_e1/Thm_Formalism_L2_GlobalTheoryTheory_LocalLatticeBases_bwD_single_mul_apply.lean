-- Prove2me | Theorems.hex_58.hex_e1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_single_mul_apply
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_single_mul_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:49:08.271777+00:00
-- url     : https://prove2.me/theorems/58e1b08c-ef8d-507f-855e-348df11fd574
-- title:
--   Local Lattice Bases: bw D single mul apply
-- statement:
--   The Local Lattice Bases construction uses the bw D single mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L96-L100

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
variable (O : Subring ℂ)
variable {O} {r : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_single_mul_apply (p q : Fin r) (x : ℂ) (M : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) :
    (Matrix.single p q x * M) a b = if a = p then x * M q b else 0 := by sorry
