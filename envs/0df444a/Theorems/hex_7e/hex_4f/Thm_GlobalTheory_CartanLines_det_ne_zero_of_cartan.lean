-- Prove2me | Theorems.hex_7e.hex_4f.Thm_GlobalTheory_CartanLines_det_ne_zero_of_cartan
-- name    : GlobalTheory.CartanLines.det_ne_zero_of_cartan
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:44:31.621531+00:00
-- url     : https://prove2.me/theorems/7e4fc125-5f00-5006-a522-cb34cf6901e1
-- title:
--   Cartan Lines: det ne zero of cartan
-- statement:
--   The Cartan Lines construction uses the det ne zero of cartan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommuteIsomSmul.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommuteIsomSmul.lean#L34-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommuteIsomSmul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory GlobalTheory.CartanLines
variable {n : ℕ}

theorem GlobalTheory.CartanLines.det_ne_zero_of_cartan {M θ : Matrix (Fin n) (Fin n) ℂ} (hθ : IsCartan M θ) : M.det ≠ 0 := by sorry
