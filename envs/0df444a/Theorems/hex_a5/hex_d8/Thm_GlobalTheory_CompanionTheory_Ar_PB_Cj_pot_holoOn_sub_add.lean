-- Prove2me | Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_pot_holoOn_sub_add
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Cj.pot_holoOn_sub_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:17:16.709903+00:00
-- url     : https://prove2.me/theorems/a5d8eb98-638e-4bf5-996f-1409bc09f6ac
-- title:
--   Cj: pot holo On sub add
-- statement:
--   The Cj construction uses the pot holo On sub add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LiftSystemRealStructure.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LiftSystemRealStructure.lean#L33-L36

import Mathlib
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_4b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullbackStatement
import Definitions.hex_1d.hex_66.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftSystemRealStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}

theorem GlobalTheory.CompanionTheory.Ar.PB.Cj.pot_holoOn_sub_add {V : Set X} {g₁ g₂ g₃ : X → ℂ} (h₁ : A.HoloOn V g₁)
    (h₂ : A.HoloOn V g₂) (h₃ : A.HoloOn V g₃) :
    A.HoloOn V (fun y => g₁ y - g₂ y + g₃ y) := by sorry
