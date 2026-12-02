-- Prove2me | Theorems.hex_ac.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_elim
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_elim
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:49:19.73591+00:00
-- url     : https://prove2.me/theorems/ac64fe5b-a24d-5460-b5a8-6f98fb5b6568
-- title:
--   Local Lattice Bases: bw E elim
-- statement:
--   The Local Lattice Bases construction uses the bw E elim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L78-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L78-L193

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_elim (hL : bwE_Loc O) (M : Matrix (Fin r) (Fin r) ℂ) (hM : bwE_Int O M)
    (hinv : ∃ M', bwE_Int O M' ∧ M' * M = 1) : M ∈ bwA_EO O r := by sorry
