-- Prove2me | Theorems.hex_7f.hex_1c.Thm_GlobalTheory_T_bounded_norm_compact_preimage
-- name    : GlobalTheory.T.bounded_norm_compact_preimage
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:32:12.417601+00:00
-- url     : https://prove2.me/theorems/7f1c703e-7a3a-55d9-a79a-14ce436a0c2f
-- title:
--   T: bounded norm compact preimage
-- statement:
--   The T construction uses the bounded norm compact preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedNormCompactPreimageStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedNormCompactPreimageStatement.lean#L8-L9

import Mathlib
import Definitions.hex_15.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormCompactPreimage
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormCompactPreimageStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bounded_norm_compact_preimage : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ → ∀ (τ : ∀ w : NumberField.InfinitePlace F, GlobalTheory.AdelicU.EmbOver E w) (C : Set (TensorProduct F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) E)), IsCompact C → ∀ R : ℝ, ∃ K : Set (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E), IsCompact K ∧ ∀ z : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E, Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sndA F) (AlgHom.id F E) z ∈ C → (∀ w, ‖GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.piInf (τ w) z‖ ≤ R) → z ∈ K := by sorry
