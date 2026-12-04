-- Prove2me | Theorems.hex_5d.hex_d7.Thm_GlobalTheory_OpenFiniteIndex_compactSpace_fixing
-- name    : GlobalTheory.OpenFiniteIndex.compactSpace_fixing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:45:58.559469+00:00
-- url     : https://prove2.me/theorems/5dd707cf-c0db-523a-9eb1-da20d06ed24b
-- title:
--   Open Finite Index: compact Space fixing
-- statement:
--   The Open Finite Index construction uses the compact Space fixing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteIndexOfIsOpenAbsGaloisFinExt.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteIndexOfIsOpenAbsGaloisFinExt.lean#L7-L11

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

theorem GlobalTheory.OpenFiniteIndex.compactSpace_fixing (l : ℕ) [Fact l.Prime] (K : FinExt l) : CompactSpace ↥(GK K) := by sorry
