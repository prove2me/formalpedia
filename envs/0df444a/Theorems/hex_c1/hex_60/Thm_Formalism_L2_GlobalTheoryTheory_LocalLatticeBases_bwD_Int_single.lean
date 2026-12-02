-- Prove2me | Theorems.hex_c1.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_Int_single
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_Int_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:12:25.304156+00:00
-- url     : https://prove2.me/theorems/c160b2cd-3aab-52f2-b006-1f8ffe6a88bf
-- title:
--   Local Lattice Bases: bw D Int single
-- statement:
--   The Local Lattice Bases construction uses the bw D Int single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L36-L39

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_Int_single (p q : Fin r) {x : ℂ} (hx : x ∈ O) : bwD_Int O (Matrix.single p q x) := by sorry
