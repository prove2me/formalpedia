-- Prove2me | Theorems.hex_9b.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_hw_rename
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.hw_rename
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:11:34.73615+00:00
-- url     : https://prove2.me/theorems/9b2e9b60-2c0e-518b-8c58-01aefe645598
-- title:
--   Trace Integrality: hw rename
-- statement:
--   The Trace Integrality construction uses the hw rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColAddGenCastSuccRename.lean#L54-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColAddGenCastSuccRename.lean#L54-L77

import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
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
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.hw_rename (R : Type) [CommRing R] {n : ℕ} (ν : Fin (n + 1) → ℕ) (hlast : ν (Fin.last n) = 0) :
    hw R (r := n + 1) (n := n + 1) le_rfl ν =
      rename (colEmb (n + 1) n) (hw R (r := n + 1) (n := n) (Nat.le_succ n) (fun s => ν s.castSucc)) := by sorry
