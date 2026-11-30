-- Prove2me | Theorems.hex_a9.hex_7d.Thm_GlobalTheory_SupMeasInv_supMeas_inv_invariant
-- name    : GlobalTheory.SupMeasInv.supMeas_inv_invariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:23:46.641411+00:00
-- url     : https://prove2.me/theorems/a97dbe86-192f-5c39-827c-18f4a91426b6
-- title:
--   Sup Meas Inv: sup Meas inv invariant
-- statement:
--   The Sup Meas Inv construction uses the sup Meas inv invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugationMeasurePreservingSemidirect.lean#L9-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugationMeasurePreservingSemidirect.lean#L9-L67

import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_2e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationMeasurePreservingSemidirect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory.SupMeas
open GlobalTheory GlobalTheory.SupMeasInv

theorem GlobalTheory.SupMeasInv.supMeas_inv_invariant {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (N Q : Subgroup G) (hnorm : ∀ h ∈ Q ⊔ N, ∀ n ∈ N, h * n * h⁻¹ ∈ N) (νN : Measure N)
    (hR : ∀ n : N, MeasurePreserving (· * n) νN νN)
    (hI : MeasurePreserving (fun n : N => n⁻¹) νN νN)
    (hC : ∀ h ∈ Q ⊔ N, ∀ f : N → N, (∀ n, (f n : G) = h * n * h⁻¹) → MeasurePreserving f νN νN) :
    MeasurePreserving (fun p : ↥(Q ⊔ N) => p⁻¹) (supMeas N Q νN) (supMeas N Q νN) := by sorry
