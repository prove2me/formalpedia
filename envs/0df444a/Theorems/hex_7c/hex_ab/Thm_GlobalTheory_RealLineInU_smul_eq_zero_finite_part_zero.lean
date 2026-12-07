-- Prove2me | Theorems.hex_7c.hex_ab.Thm_GlobalTheory_RealLineInU_smul_eq_zero_finite_part_zero
-- name    : GlobalTheory.RealLineInU.smul_eq_zero_finite_part_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:59:17.564571+00:00
-- url     : https://prove2.me/theorems/7caba78c-b82e-5433-a7e5-1fefb07d15ab
-- title:
--   Real Line In U: smul eq zero finite part zero
-- statement:
--   The Real Line In U construction uses the smul eq zero finite part zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineCorrespondsToLine.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineCorrespondsToLine.lean#L14-L26

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_4c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeApproximationUpwardIdele
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineContinuous
import Definitions.hex_32.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLine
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
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open GlobalTheory GlobalTheory.RealLineInU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.RealLineInU.smul_eq_zero_finite_part_zero (u : AF F) (hu : u.1 = 0) (z : AF F ⊗[F] E) (hz : Algebra.TensorProduct.map (sndA F) (AlgHom.id F E) z = 0) : u • z = 0 := by sorry
