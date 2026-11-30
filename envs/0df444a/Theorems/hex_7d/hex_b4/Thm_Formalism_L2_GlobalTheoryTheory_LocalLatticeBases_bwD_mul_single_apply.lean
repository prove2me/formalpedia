-- Prove2me | Theorems.hex_7d.hex_b4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_mul_single_apply
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_mul_single_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:11:44.155636+00:00
-- url     : https://prove2.me/theorems/7db401b2-fbdd-47be-9024-5578178fda29
-- title:
--   Local Lattice Bases: bw D mul single apply
-- statement:
--   The Local Lattice Bases construction uses the bw D mul single apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L102-L106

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_mul_single_apply (p q : Fin r) (x : ℂ) (M : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) :
    (M * Matrix.single p q x) a b = if b = q then M a p * x else 0 := by sorry
