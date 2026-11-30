-- Prove2me | Theorems.hex_67.hex_26.Thm_GlobalTheory_SpanRing_exists_separable_charpoly_of_isInternal
-- name    : GlobalTheory.SpanRing.exists_separable_charpoly_of_isInternal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:04:31.219481+00:00
-- url     : https://prove2.me/theorems/672669b1-746f-5017-bf33-13f11f89b1f8
-- title:
--   Span Ring: exists separable charpoly of is Internal
-- statement:
--   The Span Ring construction uses the exists separable charpoly of is Internal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCornerSeparableCharpolyOfIsInternal.lean#L46-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCornerSeparableCharpolyOfIsInternal.lean#L46-L83

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_02.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCornerSeparableCharpolyOfIsInternal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
open GlobalTheory GlobalTheory.SpanRing

theorem GlobalTheory.SpanRing.exists_separable_charpoly_of_isInternal {K : Type} [Field K] [Infinite K] {t : ℕ}
    (ι : Type) [Fintype ι] [DecidableEq ι] (W : ι → Submodule K (Fin t → K))
    (hW : DirectSum.IsInternal W) :
    ∃ D : Matrix (Fin t) (Fin t) K, (∀ j, ∀ w ∈ W j, D.mulVec w ∈ W j) ∧
      D.charpoly.Separable := by sorry
