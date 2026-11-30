-- Prove2me | Theorems.hex_9d.hex_95.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_Int_single
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_Int_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:29:55.311176+00:00
-- url     : https://prove2.me/theorems/9d9556e9-8b5e-4548-958b-0f776eac9f22
-- title:
--   Local Lattice Bases: bw E Int single
-- statement:
--   The Local Lattice Bases construction uses the bw E Int single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L36-L39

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_Int_single (p q : Fin r) {x : ℂ} (hx : x ∈ O) : bwE_Int O (Matrix.single p q x) := by sorry
