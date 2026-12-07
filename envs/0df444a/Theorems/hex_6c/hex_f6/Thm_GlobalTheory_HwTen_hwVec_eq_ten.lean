-- Prove2me | Theorems.hex_6c.hex_f6.Thm_GlobalTheory_HwTen_hwVec_eq_ten
-- name    : GlobalTheory.HwTen.hwVec_eq_ten
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:45:10.778998+00:00
-- url     : https://prove2.me/theorems/6cf6af11-cf21-57d8-9946-62a8142cbf0d
-- title:
--   Hw Ten: hw Vec eq ten
-- statement:
--   The Hw Ten construction uses the hw Vec eq ten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeadingMinorsWeightVectorEqTensorExtremalVectors.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeadingMinorsWeightVectorEqTensorExtremalVectors.lean#L35-L46

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_c9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeadingMinorsWeightVectorEqTensorExtremalVectors
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
noncomputable section
open GlobalTheory GlobalTheory.HwTen

theorem GlobalTheory.HwTen.hwVec_eq_ten : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (lam : ι → ℕ → ℤ) (lam' : ι → DomWeight n), (∀ τ (i : Fin n), (lam' τ).w i = lam τ i) → hwVec n lam = Formalism.L2.DIV.ten (fun τ => Formalism.BasicNotions.extremal ℂ n (lam' τ)) := by sorry
