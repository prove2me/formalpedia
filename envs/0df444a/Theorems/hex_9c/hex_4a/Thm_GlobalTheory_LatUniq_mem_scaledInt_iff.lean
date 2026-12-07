-- Prove2me | Theorems.hex_9c.hex_4a.Thm_GlobalTheory_LatUniq_mem_scaledInt_iff
-- name    : GlobalTheory.LatUniq.mem_scaledInt_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:44:58.714882+00:00
-- url     : https://prove2.me/theorems/9c4ac97c-7260-55ba-855d-ce8dd1f63d49
-- title:
--   Lat Uniq: mem scaled Int iff
-- statement:
--   The Lat Uniq construction uses the mem scaled Int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledLatticeTranslationInvariant.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledLatticeTranslationInvariant.lean#L17-L41

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_75.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicTemperedDistPoissonStatement
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_3e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeTranslationInvariant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LatUniq

theorem GlobalTheory.LatUniq.mem_scaledInt_iff {F : Type} [Field F] [NumberField F] {κ : Type} {a : F} (ha : a ≠ 0) (ξ : κ → F) :
    (fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ i)) ∈ GlobalTheory.EvAdm.scaledInt F κ a ↔
      ∀ i, ∃ z : 𝓞 F, ξ i = a * (z : F) := by sorry
