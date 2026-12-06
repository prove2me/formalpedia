-- Prove2me | Theorems.hex_8e.hex_a1.Thm_GlobalTheory_T_nonempty_groupAlgebraCentreLatticeAction
-- name    : GlobalTheory.T.nonempty_groupAlgebraCentreLatticeAction
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:38:15.074839+00:00
-- url     : https://prove2.me/theorems/8ea1e53d-9f8b-55c9-b200-8489abfc84ec
-- title:
--   T: nonempty group Algebra Centre Lattice Action
-- statement:
--   The T construction uses the nonempty group Algebra Centre Lattice Action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyGroupAlgebraCentreLatticeActionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyGroupAlgebraCentreLatticeActionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_cb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyGroupAlgebraCentreLatticeAction
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_dc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyGroupAlgebraCentreLatticeActionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonempty_groupAlgebraCentreLatticeAction : ∀ D : D7, (∀ i, Nonempty (Sec D i)) → ZLStable D → CenInt D → OnMtPreservesTypeV D → Nonempty (CenO D) := by sorry
