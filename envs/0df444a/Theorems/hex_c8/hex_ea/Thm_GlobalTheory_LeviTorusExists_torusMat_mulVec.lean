-- Prove2me | Theorems.hex_c8.hex_ea.Thm_GlobalTheory_LeviTorusExists_torusMat_mulVec
-- name    : GlobalTheory.LeviTorusExists.torusMat_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T22:42:02.468481+00:00
-- url     : https://prove2.me/theorems/c8ea22a9-90b0-5d0a-a7a2-ac98f1f1ba89
-- title:
--   Levi Torus Exists: torus Mat mul Vec
-- statement:
--   The Levi Torus Exists construction uses the torus Mat mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlanePairOfPair.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlanePairOfPair.lean#L30-L32

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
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
open GlobalTheory GlobalTheory.LeviTorusExists
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}
variable {c : R →+* R} {j : Matrix (Fin d) (Fin d) R}

theorem GlobalTheory.LeviTorusExists.torusMat_mulVec (x y : Fin d → R) (t s : R) (v : Fin d → R) :
    torusMat c j x y t s *ᵥ v = v + ((t - 1) * sesq c j v y) • x + ((1 - s) * sesq c j v x) • y := by sorry
