-- Prove2me | Theorems.hex_b7.hex_ad.Thm_GlobalTheory_CongTop_properties
-- name    : GlobalTheory.CongTop.properties
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:32:48.190996+00:00
-- url     : https://prove2.me/theorems/b7ad0cce-954b-5a52-9968-cac0c5ab59f7
-- title:
--   Cong Top: properties
-- statement:
--   The Cong Top construction uses the properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L186-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L186-L225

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

theorem GlobalTheory.CongTop.properties [T2Space A] [SecondCountableTopology A]
    (R : Subring A) (ho : IsOpen (R : Set A)) (hc : IsCompact (R : Set A))
    (Λ : Submodule S (n → A)) (u v : A) (hu' : IsUnit u) (hv' : IsUnit v)
    (hu : ∀ w : n → A, (∀ i, w i ∈ R) → (fun i => u * w i) ∈ Λ)
    (hv : ∀ w ∈ Λ, ∀ i, v * w i ∈ R)
    (hun : ∀ g : ℕ, 1 ≤ g → IsUnit (g : A)) (h0 : ∀ W ∈ 𝓝 (0 : A), ∃ g : ℕ, 1 ≤ g ∧ (g : A) ∈ W)
    (σ : A →+* A) (hσ : Continuous σ) (J : Matrix n n A)
    [t : TopologicalSpace (Formalism.UG.UJ σ J)] [ht : IsTopologicalGroup (Formalism.UG.UJ σ J)]
    (h1 : ∀ g : ℕ, 1 ≤ g → IsOpen {x : Formalism.UG.UJ σ J | (x : GL n A) ∈ cong Λ g})
    (h2 : ∀ W ∈ 𝓝 (1 : Formalism.UG.UJ σ J), ∃ g : ℕ, 1 ≤ g ∧ {x : Formalism.UG.UJ σ J | (x : GL n A) ∈ cong Λ g} ⊆ W) :
    T2Space (Formalism.UG.UJ σ J) ∧ LocallyCompactSpace (Formalism.UG.UJ σ J) ∧ SecondCountableTopology (Formalism.UG.UJ σ J) ∧
      IsCompact {x : Formalism.UG.UJ σ J | (x : GL n A) ∈ Formalism.UG.stabGL Λ} ∧
      IsOpen {x : Formalism.UG.UJ σ J | (x : GL n A) ∈ Formalism.UG.stabGL Λ} := by sorry
