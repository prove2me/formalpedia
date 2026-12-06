-- Prove2me | Theorems.hex_bc.hex_ba.Thm_GlobalTheory_IndLine_LeviK_proj_left
-- name    : GlobalTheory.IndLine.LeviK.proj_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:04:19.218229+00:00
-- url     : https://prove2.me/theorems/bcba29d5-c33f-5cfa-8eff-6a640396d69b
-- title:
--   Levi K: proj left
-- statement:
--   The Levi K construction uses the proj left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCompactOpenLift.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCompactOpenLift.lean#L97-L99

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_8f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCompactOpenLift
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine GlobalTheory.IndLine.LeviK
variable {K : Type} [Field K] (c : K →+* K) {d d₁ : ℕ} (J : Matrix (Fin d) (Fin d) K) (J₁ : Matrix (Fin d₁) (Fin d₁) K)
  (ι : Matrix (Fin d) (Fin d₁) K)
variable {c J J₁ ι}

theorem GlobalTheory.IndLine.LeviK.proj_left (hd : J₁.det ≠ 0) : J * ι.map c = (proj c J J₁ ι)ᵀ * J₁ := by sorry
