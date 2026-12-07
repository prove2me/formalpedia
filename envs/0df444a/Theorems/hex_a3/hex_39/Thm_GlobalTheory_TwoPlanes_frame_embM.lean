-- Prove2me | Theorems.hex_a3.hex_39.Thm_GlobalTheory_TwoPlanes_frame_embM
-- name    : GlobalTheory.TwoPlanes.frame_embM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:21:58.962519+00:00
-- url     : https://prove2.me/theorems/a3397adc-3093-5adc-910e-28c5226e73b7
-- title:
--   Two Planes: frame emb M
-- statement:
--   The Two Planes construction uses the frame emb M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanesDoubleRestrictionModel.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanesDoubleRestrictionModel.lean#L44-L47

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_9a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBaseChangeMatrix
import Definitions.hex_b6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticExtensionSymplecticCoordinates
import Definitions.hex_91.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanesDoubleRestrictionModel
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n m d n₁ d₁ : ℕ}

theorem GlobalTheory.TwoPlanes.frame_embM (x y : Fin n → S) (ι : Matrix (Fin n) (Fin n₁) S) (x' y' : Fin d → S) (ι' : Matrix (Fin d) (Fin d₁) S)
    (z : Matrix (Fin n₁) (Fin d₁) S) : frame x y ι * embM z * (frame x' y' ι')ᵀ = ι * z * ι'ᵀ := by sorry
