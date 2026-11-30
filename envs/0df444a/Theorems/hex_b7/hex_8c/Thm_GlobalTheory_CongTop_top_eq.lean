-- Prove2me | Theorems.hex_b7.hex_8c.Thm_GlobalTheory_CongTop_top_eq
-- name    : GlobalTheory.CongTop.top_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:33:35.668543+00:00
-- url     : https://prove2.me/theorems/b78c72be-f55f-5770-8df4-eb3c867a3fa0
-- title:
--   Cong Top: top eq
-- statement:
--   The Cong Top construction uses the top eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L153-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L153-L168

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongTop
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
  {S : Type} [CommRing S] [Algebra S A]
variable [TopologicalSpace A] [IsTopologicalRing A]

theorem GlobalTheory.CongTop.top_eq {Λ : Submodule S (n → A)} (ho : IsOpen (Λ : Set (n → A)))
    (hc : IsCompact (Λ : Set (n → A))) (u : Aˣ) (hu : ∀ j, (Pi.single j (u : A) : n → A) ∈ Λ)
    (hun : ∀ g : ℕ, 1 ≤ g → IsUnit (g : A)) (h0 : ∀ W ∈ 𝓝 (0 : A), ∃ g : ℕ, 1 ≤ g ∧ (g : A) ∈ W)
    (U : Subgroup (GL n A)) (t : TopologicalSpace U) (ht : @IsTopologicalGroup U t _)
    (h1 : ∀ g : ℕ, 1 ≤ g → IsOpen[t] {x : U | (x : GL n A) ∈ cong Λ g})
    (h2 : ∀ W ∈ @nhds U t 1, ∃ g : ℕ, 1 ≤ g ∧ {x : U | (x : GL n A) ∈ cong Λ g} ⊆ W) :
    t = instTopologicalSpaceSubtype := by sorry
