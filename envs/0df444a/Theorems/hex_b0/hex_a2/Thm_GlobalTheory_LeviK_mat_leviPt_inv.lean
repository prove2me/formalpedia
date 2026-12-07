-- Prove2me | Theorems.hex_b0.hex_a2.Thm_GlobalTheory_LeviK_mat_leviPt_inv
-- name    : GlobalTheory.LeviK.mat_leviPt_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:11.154716+00:00
-- url     : https://prove2.me/theorems/b0a2185b-9094-5083-8acb-631de9208563
-- title:
--   Levi K: mat levi Pt inv
-- statement:
--   The Levi K construction uses the mat levi Pt inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviMaximalCompactExists.lean#L191-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviMaximalCompactExists.lean#L191-L192

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_13.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMaximalCompactExists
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
noncomputable section
open GlobalTheory GlobalTheory.LeviK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {d d₁ : ℕ} {J : Matrix (Fin d) (Fin d) E} {J₁ : Matrix (Fin d₁) (Fin d₁) E}

theorem GlobalTheory.LeviK.mat_leviPt_inv (I : Matrix (Fin d) (Fin d₁) (AE F E)) (Q : Matrix (Fin d₁) (Fin d) (AE F E)) (hQI : Q * I = 1) hu (k : UA σ J₁) :
    mat (leviPt (J := J) I Q hQI hu k)⁻¹ = lev I Q (mat k⁻¹ - 1) := by sorry
