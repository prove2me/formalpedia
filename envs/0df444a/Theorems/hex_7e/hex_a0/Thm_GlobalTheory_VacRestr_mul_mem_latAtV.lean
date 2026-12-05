-- Prove2me | Theorems.hex_7e.hex_a0.Thm_GlobalTheory_VacRestr_mul_mem_latAtV
-- name    : GlobalTheory.VacRestr.mul_mem_latAtV
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:47:59.88821+00:00
-- url     : https://prove2.me/theorems/7ea034c3-e76b-5b5f-a356-e379c70378d1
-- title:
--   Vac Restr: mul mem lat At V
-- statement:
--   The Vac Restr construction uses the mul mem lat At V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCoordinateInjectionDarboux.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCoordinateInjectionDarboux.lean#L53-L65

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_9a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBaseChangeMatrix
import Definitions.hex_14.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionDarboux
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.VacRestr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.VacRestr.mul_mem_latAtV {n d n₁ : ℕ} (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (ι : Matrix (Fin n) (Fin n₁) E)
    (hlow : ∀ u, u ∈ X₁.L ↔ ι *ᵥ u ∈ X.L) (v : Pl F) :
    ∀ z ∈ latAtV X₁ W v, incM F ι * z ∈ latAtV X W v := by sorry
