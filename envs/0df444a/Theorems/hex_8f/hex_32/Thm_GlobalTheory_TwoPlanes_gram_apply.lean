-- Prove2me | Theorems.hex_8f.hex_32.Thm_GlobalTheory_TwoPlanes_gram_apply
-- name    : GlobalTheory.TwoPlanes.gram_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:18:32.81949+00:00
-- url     : https://prove2.me/theorems/8f32914d-99df-5425-aa2a-e9a7bec2a5d9
-- title:
--   Two Planes: gram apply
-- statement:
--   The Two Planes construction uses the gram apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanesDoubleRestrictionModel.lean#L198-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanesDoubleRestrictionModel.lean#L198-L202

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_9a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBaseChangeMatrix
import Definitions.hex_b6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticExtensionSymplecticCoordinates
import Definitions.hex_91.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanesDoubleRestrictionModel
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_61.hex_5e.Thm_GlobalTheory_SiegelSet_gram_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
noncomputable section
open GlobalTheory GlobalTheory.TwoPlanes
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n m : ℕ}

theorem GlobalTheory.TwoPlanes.gram_apply (σ : E →ₐ[F] E) {α : Type} [Fintype α] (J : Matrix (Fin n) (Fin n) E) (P : Matrix (Fin n) α E) (a b : α) :
    (Pᵀ * J * P.map σ) a b = form σ J (fun r => P r a) (fun r => P r b) := by sorry
