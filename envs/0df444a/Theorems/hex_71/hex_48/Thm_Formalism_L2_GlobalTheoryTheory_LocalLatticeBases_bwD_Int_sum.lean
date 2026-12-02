-- Prove2me | Theorems.hex_71.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_Int_sum
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_Int_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:12:27.719847+00:00
-- url     : https://prove2.me/theorems/7148ddb9-ac7b-54e4-985c-8ae46ed8a479
-- title:
--   Local Lattice Bases: bw D Int sum
-- statement:
--   The Local Lattice Bases construction uses the bw D Int sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwDecomp.lean#L41-L43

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_Int_sum {ι : Type} (s : Finset ι) (X : ι → Matrix (Fin r) (Fin r) ℂ) (h : ∀ i ∈ s, bwD_Int O (X i)) :
    bwD_Int O (∑ i ∈ s, X i) := by sorry
