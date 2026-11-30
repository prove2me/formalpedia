-- Prove2me | Theorems.hex_9e.hex_63.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_detShift_shiftW
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.detShift_shiftW
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:53:09.897109+00:00
-- url     : https://prove2.me/theorems/9e6366b4-d32b-47ce-a093-355b1d6abae6
-- title:
--   Trace Integrality: det Shift shift W
-- statement:
--   The Trace Integrality construction uses the det Shift shift W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingLinkFamilyNormalised.lean#L148-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingLinkFamilyNormalised.lean#L148-L152

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_c1.hex_05.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Interlace
import Definitions.hex_ed.hex_dc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFockbLemmas
import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.detShift_shiftW {N : ℕ} (lam : DomWeight N) (c : ℤ) (hN : 0 < N) :
    (shiftW lam c).detShift = lam.detShift + c := by sorry
