-- Prove2me | Theorems.hex_cf.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rowGen_rename
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rowGen_rename
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:54:09.086526+00:00
-- url     : https://prove2.me/theorems/cf3b27b2-fc7f-5f8e-a8d5-3ec0efaa9e07
-- title:
--   Trace Integrality: row Gen rename
-- statement:
--   The Trace Integrality construction uses the row Gen rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColAddGenCastSuccRename.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColAddGenCastSuccRename.lean#L12-L24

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rowGen_rename (R : Type) [CommRing R] {r n : ℕ} (a b : Fin r) (f : MvPolynomial (Fin r × Fin n) R) :
    rowGen R a b (rename (colEmb r n) f) =
      Polynomial.map ((rename (colEmb r n) : MvPolynomial (Fin r × Fin n) R →ₐ[R] MvPolynomial (Fin r × Fin (n + 1)) R) :
        MvPolynomial (Fin r × Fin n) R →+* MvPolynomial (Fin r × Fin (n + 1)) R) (rowGen R a b f) := by sorry
