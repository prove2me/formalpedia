-- Prove2me | Theorems.hex_70.hex_07.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_interlacing_degree_shift
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.interlacing_degree_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:54:12.132011+00:00
-- url     : https://prove2.me/theorems/700791a4-aa94-525e-94ae-fadf034607c4
-- title:
--   Trace Integrality: interlacing degree shift
-- statement:
--   The Trace Integrality construction uses the interlacing degree shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingLinkFamilyNormalised.lean#L229-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingLinkFamilyNormalised.lean#L229-L232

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.interlacing_degree_shift {n : ℕ} (lam : Fin (n + 1) → ℤ) (sg : Fin n → ℤ) (c : ℤ) :
    Formalism.BranchingDeterminantCap.d0 (fun i => lam i + c) (fun i => sg i + c) = Formalism.BranchingDeterminantCap.d0 lam sg := by sorry
