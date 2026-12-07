-- Prove2me | Theorems.hex_6d.hex_05.Thm_GlobalTheory_KInfLevi_mul_eq_of_fix
-- name    : GlobalTheory.KInfLevi.mul_eq_of_fix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:49:30.71673+00:00
-- url     : https://prove2.me/theorems/6d05e19f-6222-5db7-8839-28e89833319e
-- title:
--   KInf Levi: mul eq of fix
-- statement:
--   The KInf Levi construction uses the mul eq of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealLineFirst.lean#L40-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealLineFirst.lean#L40-L60

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_62.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCompactLeviLift
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_14.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineFirst
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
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
open GlobalTheory GlobalTheory.KInfLevi
open Matrix
variable {R : Type} [CommRing R] {d d₁ : ℕ}

theorem GlobalTheory.KInfLevi.mul_eq_of_fix {K : Matrix (Fin d) (Fin d) R} {ι : Matrix (Fin d) (Fin d₁) R} {π : Matrix (Fin d₁) (Fin d) R}
    {x y r r' : Fin d → R}
    (hQ : Matrix.of (fun i j => x i * r j) + ι * π - Matrix.of (fun i j => y i * r' j) = 1)
    (hπι : π * ι = 1) (hr : r ᵥ* K = r) (hr' : r' ᵥ* K = r') : K * ι = ι * (π * K * ι) := by sorry
