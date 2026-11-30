-- Prove2me | Theorems.hex_cb.hex_f9.Thm_GlobalTheory_CycRoots_exists_ev
-- name    : GlobalTheory.CycRoots.exists_ev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:38:25.124529+00:00
-- url     : https://prove2.me/theorems/cbf951b0-fab2-4fec-a591-7db8963c523c
-- title:
--   Cyc Roots: exists ev
-- statement:
--   The Cyc Roots construction uses the exists ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoprimeVal.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoprimeVal.lean#L12-L18

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCosetRepresentativesOfFiniteSubgroupPadicIStatement
import Definitions.hex_27.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoprimeVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.CycFr IsLocalRing
open GlobalTheory GlobalTheory.CycRoots

theorem GlobalTheory.CycRoots.exists_ev {O : Type} [CommRing O] (I : Ideal O) [IsAdicComplete I O] (x : O) (hx : x ∈ I) :
    ∃ ev : O⟦X⟧ →ₐ[O] O, ev X = x ∧ ∀ f, X - C x ∣ f - C (ev f) := by sorry
