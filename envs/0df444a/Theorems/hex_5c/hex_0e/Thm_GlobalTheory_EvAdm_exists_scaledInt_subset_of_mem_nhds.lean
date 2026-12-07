-- Prove2me | Theorems.hex_5c.hex_0e.Thm_GlobalTheory_EvAdm_exists_scaledInt_subset_of_mem_nhds
-- name    : GlobalTheory.EvAdm.exists_scaledInt_subset_of_mem_nhds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:45:35.407424+00:00
-- url     : https://prove2.me/theorems/5c0e3583-18b5-5e72-8b7f-641573b8f71a
-- title:
--   Ev Adm: exists scaled Int subset of mem nhds
-- statement:
--   The Ev Adm construction uses the exists scaled Int subset of mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScaledIntegralFiniteAdelePointsSubsetNhds.lean#L122-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScaledIntegralFiniteAdelePointsSubsetNhds.lean#L122-L135

import Mathlib
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_05.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaledIntegralFiniteAdelePointsSubsetNhds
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

theorem GlobalTheory.EvAdm.exists_scaledInt_subset_of_mem_nhds : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ]
    (W : Set (κ → FiniteAdeleRing (𝓞 F) F)),
    W ∈ 𝓝 (0 : κ → FiniteAdeleRing (𝓞 F) F) → ∃ a : F, a ≠ 0 ∧
      (scaledInt F κ a : Set (κ → FiniteAdeleRing (𝓞 F) F)) ⊆ W := by sorry
