-- Prove2me | Theorems.hex_a0.hex_22.Thm_GlobalTheory_WeilAdm_mixedSpaceVecPairAsAdeles_real_smul
-- name    : GlobalTheory.WeilAdm.mixedSpaceVecPairAsAdeles_real_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:24:47.519776+00:00
-- url     : https://prove2.me/theorems/a0226428-5962-55b9-82db-515a3062be3c
-- title:
--   Weil Adm: mixed Space Vec Pair As Adeles real smul
-- statement:
--   The Weil Adm construction uses the mixed Space Vec Pair As Adeles real smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleLinearEquivRestrictsRealLinearEquivArchimed.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleLinearEquivRestrictsRealLinearEquivArchimed.lean#L101-L103

import Mathlib
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceVecPairAsAdeles
import Definitions.hex_bf.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleLinearEquivRestrictsRealLinearEquivArchimed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.WeilAdm
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.WeilAdm.mixedSpaceVecPairAsAdeles_real_smul (t : ℝ) (v : (κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F)) :
    mixedSpaceVecPairAsAdeles F (t • v) = rAd (F := F) t • mixedSpaceVecPairAsAdeles F v := by sorry
