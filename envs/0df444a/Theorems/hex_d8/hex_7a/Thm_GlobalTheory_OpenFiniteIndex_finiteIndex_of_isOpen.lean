-- Prove2me | Theorems.hex_d8.hex_7a.Thm_GlobalTheory_OpenFiniteIndex_finiteIndex_of_isOpen
-- name    : GlobalTheory.OpenFiniteIndex.finiteIndex_of_isOpen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:46:12.903585+00:00
-- url     : https://prove2.me/theorems/d87a3740-11bf-5b06-9c3c-d03dc3e02e68
-- title:
--   Open Finite Index: finite Index of is Open
-- statement:
--   The Open Finite Index construction uses the finite Index of is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteIndexOfIsOpenAbsGaloisFinExt.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteIndexOfIsOpenAbsGaloisFinExt.lean#L13-L18

import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_d9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIndexOfIsOpenAbsGaloisFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon
open scoped Formalism.Per
open GlobalTheory GlobalTheory.OpenFiniteIndex

theorem GlobalTheory.OpenFiniteIndex.finiteIndex_of_isOpen : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (H : Subgroup ↥(GK K)),
    IsOpen (H : Set ↥(GK K)) → H.FiniteIndex := by sorry
