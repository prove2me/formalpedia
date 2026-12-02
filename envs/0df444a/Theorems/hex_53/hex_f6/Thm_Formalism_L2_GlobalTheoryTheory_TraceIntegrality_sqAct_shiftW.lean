-- Prove2me | Theorems.hex_53.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sqAct_shiftW
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.sqAct_shiftW
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:45:27.645128+00:00
-- url     : https://prove2.me/theorems/53f6b591-ca89-5dae-a8d6-8a56c520569d
-- title:
--   Trace Integrality: sq Act shift W
-- statement:
--   The Trace Integrality construction uses the sq Act shift W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingLinkFamilyNormalised.lean#L185-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingLinkFamilyNormalised.lean#L185-L197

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.sqAct_shiftW (R : Type) [CommRing R] {N : ℕ} (lam : DomWeight N) (c : ℤ) (g : GL (Fin N) R)
    (f : MvPolynomial (Fin N × Fin N) R) :
    sqAct R N (shiftW lam c) g f = detPow R N g c • sqAct R N lam g f := by sorry
