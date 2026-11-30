-- Prove2me | Theorems.hex_9b.hex_fc.Thm_GlobalTheory_FdTransfer_isFundamentalDomain_inclusion_image
-- name    : GlobalTheory.FdTransfer.isFundamentalDomain_inclusion_image
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:23:37.541174+00:00
-- url     : https://prove2.me/theorems/9bfc0212-e503-4683-ade0-32781cadc19c
-- title:
--   Fd Transfer: is Fundamental Domain inclusion image
-- statement:
--   The Fd Transfer construction uses the is Fundamental Domain inclusion image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CountableTransversalMeasureExtension.lean#L9-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CountableTransversalMeasureExtension.lean#L9-L115

import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_50.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountableTransversalMeasureExtension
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
open GlobalTheory GlobalTheory.FdTransfer

theorem GlobalTheory.FdTransfer.isFundamentalDomain_inclusion_image
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (N Q R : Subgroup G) [Countable R] (hN : IsClosed (N : Set G))
    (hcov : ∀ h ∈ Q ⊔ N, ∃ r ∈ R, r * h ∈ N) (νN : Measure N) (ν : Measure ↥(Q ⊔ N))
    (hmass : ∀ A : Set N, ν (Subgroup.inclusion (le_sup_right : N ≤ Q ⊔ N) '' A) = νN A)
    (hinv : ∀ h : ↥(Q ⊔ N), MeasurePreserving (h * ·) ν ν)
    (E : Set N) (hE : IsFundamentalDomain (R.subgroupOf N) E νN) :
    IsFundamentalDomain (R.subgroupOf (Q ⊔ N))
      (Subgroup.inclusion (le_sup_right : N ≤ Q ⊔ N) '' E) ν := by sorry
