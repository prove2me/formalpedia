-- Prove2me | Theorems.hex_cd.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_elim
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_elim
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:01:04.544127+00:00
-- url     : https://prove2.me/theorems/cd2ca862-1ef0-50e3-ad69-a374ffb85ff2
-- title:
--   Local Lattice Bases: bw D elim
-- statement:
--   The Local Lattice Bases construction uses the bw D elim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L130-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L130-L255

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_elim (hL : bwD_Loc O) (M : Matrix (Fin r) (Fin r) ℂ) (hM : bwD_Int O M)
    (hinv : ∃ M', bwD_Int O M' ∧ M' * M = 1) : M ∈ bwA_EO O r := by sorry
