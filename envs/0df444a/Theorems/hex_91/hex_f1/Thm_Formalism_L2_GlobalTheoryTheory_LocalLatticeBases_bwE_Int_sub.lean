-- Prove2me | Theorems.hex_91.hex_f1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_Int_sub
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_Int_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T13:10:34.482981+00:00
-- url     : https://prove2.me/theorems/91f1e5b0-0618-5052-96f7-20e4bc82595b
-- title:
--   Local Lattice Bases: bw E Int sub
-- statement:
--   The Local Lattice Bases construction uses the bw E Int sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L29-L30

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_Int_sub {A B : Matrix (Fin r) (Fin r) ℂ} (hA : bwE_Int O A) (hB : bwE_Int O B) : bwE_Int O (A - B) := by sorry
