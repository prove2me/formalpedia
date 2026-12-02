-- Prove2me | Theorems.hex_62.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_Int_one
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_Int_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T13:10:34.046801+00:00
-- url     : https://prove2.me/theorems/62349347-53f3-5dc1-ae5b-f995553ea25f
-- title:
--   Local Lattice Bases: bw E Int one
-- statement:
--   The Local Lattice Bases construction uses the bw E Int one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L21-L24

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_Int_one : bwE_Int O (1 : Matrix (Fin r) (Fin r) ℂ) := by sorry
