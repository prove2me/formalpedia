-- Prove2me | Theorems.hex_9f.hex_08.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rename_mem_dualWeyl
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rename_mem_dualWeyl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:35.980132+00:00
-- url     : https://prove2.me/theorems/9f08aba6-fd2c-5c23-b73c-ac889ff846b2
-- title:
--   Trace Integrality: rename mem dual Weyl
-- statement:
--   The Trace Integrality construction uses the rename mem dual Weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColAddGenCastSuccRename.lean#L182-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColAddGenCastSuccRename.lean#L182-L222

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rename_mem_dualWeyl (R : Type) [CommRing R] {n : ℕ} (ν : Fin (n + 1) → ℕ) (hlast : ν (Fin.last n) = 0)
    (f : MvPolynomial (Fin (n + 1) × Fin n) R) (hf : f ∈ dualWeyl R (n + 1) n (fun s => ν s.castSucc)) :
    rename (colEmb (n + 1) n) f ∈ dualWeyl R (n + 1) (n + 1) ν := by sorry
