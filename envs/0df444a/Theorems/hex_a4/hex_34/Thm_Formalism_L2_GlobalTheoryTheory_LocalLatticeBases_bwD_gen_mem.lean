-- Prove2me | Theorems.hex_a4.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_gen_mem
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_gen_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:01:04.618884+00:00
-- url     : https://prove2.me/theorems/a4340185-dff9-5a0c-8bd6-b9b47f647808
-- title:
--   Local Lattice Bases: bw D gen mem
-- statement:
--   The Local Lattice Bases construction uses the bw D gen mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L58-L60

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_gen_mem (p q : Fin r) {x : ℂ} (hx : x ∈ O) : (1 + Matrix.single p q x) ∈ bwA_EO O r := by sorry
