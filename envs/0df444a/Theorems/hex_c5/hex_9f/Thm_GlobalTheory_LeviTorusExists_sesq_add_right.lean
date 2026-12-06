-- Prove2me | Theorems.hex_c5.hex_9f.Thm_GlobalTheory_LeviTorusExists_sesq_add_right
-- name    : GlobalTheory.LeviTorusExists.sesq_add_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T22:51:26.328221+00:00
-- url     : https://prove2.me/theorems/c59fda77-d2b5-5171-82a5-d0ef4c914487
-- title:
--   Levi Torus Exists: sesq add right
-- statement:
--   The Levi Torus Exists construction uses the sesq add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlanePairOfPair.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlanePairOfPair.lean#L40-L42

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

theorem GlobalTheory.LeviTorusExists.sesq_add_right (u w w' : Fin d → R) : sesq c j u (w + w') = sesq c j u w + sesq c j u w' := by sorry
