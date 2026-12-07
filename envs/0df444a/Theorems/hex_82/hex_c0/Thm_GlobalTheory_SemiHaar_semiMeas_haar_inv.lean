-- Prove2me | Theorems.hex_82.hex_c0.Thm_GlobalTheory_SemiHaar_semiMeas_haar_inv
-- name    : GlobalTheory.SemiHaar.semiMeas_haar_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T20:52:14.702014+00:00
-- url     : https://prove2.me/theorems/82c0954c-f2aa-569a-a93b-102661cffe2c
-- title:
--   Semi Haar: semi Meas haar inv
-- statement:
--   The Semi Haar construction uses the semi Meas haar inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqSemiMeasOfCovolOne.lean#L269-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqSemiMeasOfCovolOne.lean#L269-L290

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_eb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasIsMulLeftInvariant
import Definitions.hex_ac.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasFiniteOnCompactsAndOpenPos
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Function GlobalTheory.MixPer
open scoped Pointwise NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiHaar
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (N : Subgroup G) (s : H →* G) (hN : IsClosed (N : Set G)) (hs : Continuous s)
  (hnorm : ∀ n ∈ N, ∀ h, s h * n * (s h)⁻¹ ∈ N)
include hN hs hnorm

theorem GlobalTheory.SemiHaar.semiMeas_haar_inv (hp : ∃ p : (N ⊔ s.range : Subgroup G) → H, Continuous p ∧ ∀ (h : H) (n : N), p (mk N s (h, n)) = h)
    (Γ : Subgroup G) [Countable Γ] (Λ : Subgroup H) [Countable Λ] (hΛ : ∀ δ ∈ Λ, s δ ∈ Γ) {K : Set H} (hK : IsCompact K)
    (hcov : ∀ h, ∃ δ ∈ Λ, δ * h ∈ K) (μ : Measure H) [μ.IsHaarMeasure] {𝓕 : Set H} (h𝓕 : IsFundamentalDomain Λ 𝓕 μ)
    (ν : Measure N) [ν.IsHaarMeasure] {𝓝 : Set N} (h𝓝 : IsFundamentalDomain (Γ.subgroupOf N) 𝓝 ν) (hfin : ν 𝓝 ≠ ⊤) :
    (semiMeas N s μ ν).IsHaarMeasure ∧ (semiMeas N s μ ν).IsInvInvariant := by sorry
