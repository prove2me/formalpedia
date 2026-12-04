-- Prove2me | Theorems.hex_80.hex_46.Thm_PositivityTheory_ThKF_W_exists_schwartz_slice
-- name    : PositivityTheory.ThKF.W.exists_schwartz_slice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:53:02.28342+00:00
-- url     : https://prove2.me/theorems/8046ecd8-9473-5fbf-ad91-c2db3a7f0898
-- title:
--   W: exists schwartz slice
-- statement:
--   The W construction uses the exists schwartz slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ArchimedeanUnitIdempotentSmulMixedSpaceVecPairAs.lean#L103-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ArchimedeanUnitIdempotentSmulMixedSpaceVecPairAs.lean#L103-L121

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_bb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableOfRapidDecay
import Definitions.hex_cc.hex_ec.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanUnitIdempotentSmulMixedSpaceVecPairAs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.W
variable (F : Type) [Field F] [NumberField F]
variable {F}

theorem PositivityTheory.ThKF.W.exists_schwartz_slice {κ : Type} [Fintype κ] (Φ : (κ → AdeleRing (𝓞 F) F) → ℂ)
    (hΦ : Φ ∈ GlobalTheory.WeilM.schA F κ) (y : κ → FiniteAdeleRing (𝓞 F) F) :
    ∃ s : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ, ∀ z, s z = slice F Φ y z := by sorry
