-- Prove2me | Theorems.hex_cf.hex_72.Thm_GlobalTheory_UnipComm_nondeg
-- name    : GlobalTheory.UnipComm.nondeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:32:36.166476+00:00
-- url     : https://prove2.me/theorems/cf72afbd-6b54-58c4-a6ff-84e6694c33b1
-- title:
--   Unip Comm: nondeg
-- statement:
--   The Unip Comm construction uses the nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterMultiplicativeStabilizer.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterMultiplicativeStabilizer.lean#L62-L75

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeStabP
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
import Definitions.hex_4c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusHyperbolicPairStatement
import Definitions.hex_76.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizer
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipComm
open Matrix GlobalTheory.LeviTorusExists
variable {R : Type} [CommRing R] {d d₁ : ℕ} {c : R →+* R} {j : Matrix (Fin d) (Fin d) R}

theorem GlobalTheory.UnipComm.nondeg {ι : Matrix (Fin d) (Fin d₁) R} {j₁ : Matrix (Fin d₁) (Fin d₁) R} (hgram : ιᵀ * j * ι.map c = j₁)
    (hdet : IsUnit j₁.det) (z : Fin d₁ → R) (h : ∀ z', sesq c j (ι *ᵥ z) (ι *ᵥ z') = 0) : z = 0 := by sorry
