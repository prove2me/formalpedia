-- Prove2me | Theorems.hex_8c.hex_e1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_secondBranchInclusionLength_of_lemB
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.secondBranchInclusionLength_of_lemB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:21:43.293754+00:00
-- url     : https://prove2.me/theorems/8ce18af2-ab10-5828-999e-06907da891f9
-- title:
--   Local Lattice Bases: second Branch Inclusion Length of lem B
-- statement:
--   The Local Lattice Bases construction uses the second Branch Inclusion Length of lem B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/CongruenceNoKernelOfHeckeRamified.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/CongruenceNoKernelOfHeckeRamified.lean#L34-L37

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts
variable (D : D7) (u : D.what₂.Word)
variable {D u}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.secondBranchInclusionLength_of_lemB (hB : LemB D u) : SecondBranchInclusionLength D u := by sorry
