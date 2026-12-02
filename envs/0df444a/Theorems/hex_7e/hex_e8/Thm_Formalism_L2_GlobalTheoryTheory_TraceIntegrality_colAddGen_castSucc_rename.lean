-- Prove2me | Theorems.hex_7e.hex_e8.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_colAddGen_castSucc_rename
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.colAddGen_castSucc_rename
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:54:07.402183+00:00
-- url     : https://prove2.me/theorems/7ee8d79a-403f-59c6-bbb5-d518984d5bde
-- title:
--   Trace Integrality: col Add Gen cast Succ rename
-- statement:
--   The Trace Integrality construction uses the col Add Gen cast Succ rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColAddGenCastSuccRename.lean#L162-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColAddGenCastSuccRename.lean#L162-L180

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.colAddGen_castSucc_rename (R : Type) [CommRing R] {r n : ℕ} (l j : Fin n)
    (f : MvPolynomial (Fin r × Fin n) R) :
    colAddGen R l.castSucc j.castSucc (rename (colEmb r n) f) =
      rename (Option.map (colEmb r n)) (colAddGen R l j f) := by sorry
