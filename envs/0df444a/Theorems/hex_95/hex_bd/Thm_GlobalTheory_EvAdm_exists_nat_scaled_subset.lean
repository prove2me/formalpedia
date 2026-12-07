-- Prove2me | Theorems.hex_95.hex_bd.Thm_GlobalTheory_EvAdm_exists_nat_scaled_subset
-- name    : GlobalTheory.EvAdm.exists_nat_scaled_subset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:32:37.537744+00:00
-- url     : https://prove2.me/theorems/95bdbcc0-ecdc-5a36-82aa-f5b8cbf7ccd5
-- title:
--   Ev Adm: exists nat scaled subset
-- statement:
--   The Ev Adm construction uses the exists nat scaled subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScaledIntegralFiniteAdelePointsSubsetNhds.lean#L28-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScaledIntegralFiniteAdelePointsSubsetNhds.lean#L28-L116

import Mathlib
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_05.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaledIntegralFiniteAdelePointsSubsetNhds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.EvAdm
noncomputable section
open GlobalTheory GlobalTheory.EvAdm

theorem GlobalTheory.EvAdm.exists_nat_scaled_subset (F : Type) [Field F] [NumberField F]
    (U : Set (FiniteAdeleRing (𝓞 F) F)) (hU : U ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 F) F)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ m : ℕ, m ≠ 0 → N ∣ m → ∀ x : FiniteAdeleRing (𝓞 F) F,
      (∀ v : HeightOneSpectrum (𝓞 F),
        (algebraMap F (v.adicCompletion F) (m : F))⁻¹ * x v ∈ v.adicCompletionIntegers F) → x ∈ U := by sorry
