-- Prove2me | Theorems.hex_c6.hex_06.Thm_GlobalTheory_LocM_Cht_CompletedClosure_exists_scf_equiv
-- name    : GlobalTheory.LocM.Cht.CompletedClosure.exists_scf_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T14:01:53.340865+00:00
-- url     : https://prove2.me/theorems/c6069862-4c6a-5058-a201-bf8f9be942a1
-- title:
--   Completed Closure: exists scf equiv
-- statement:
--   The Completed Closure construction uses the exists scf equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDiscreteValuationRingIntO.lean#L64-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDiscreteValuationRingIntO.lean#L64-L92

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_e6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEmbeddingCompleteAlgClosedFixedCarrier
import Definitions.hex_63.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingIntO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Cardinal
open Formalism.MainNotions.DIV.Cons (SCF intO BigT)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.CompletedClosure

theorem GlobalTheory.LocM.Cht.CompletedClosure.exists_scf_equiv {p : ℕ} {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [CharZero C] (hp : ‖(p : C)‖ = (p : ℝ)⁻¹) (hC : #C ≤ 𝔠) :
    ∃ (D : SCF p) (e : C →+* ↥D.S), (∀ x, ‖e x‖ = ‖x‖) ∧ Function.Surjective e := by sorry
