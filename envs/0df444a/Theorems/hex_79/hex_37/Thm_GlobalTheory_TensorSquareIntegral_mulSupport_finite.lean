-- Prove2me | Theorems.hex_79.hex_37.Thm_GlobalTheory_TensorSquareIntegral_mulSupport_finite
-- name    : GlobalTheory.TensorSquareIntegral.mulSupport_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:00:15.987864+00:00
-- url     : https://prove2.me/theorems/79374857-0626-5210-9b80-a05a3b6a35e8
-- title:
--   Tensor Square Integral: mul Support finite
-- statement:
--   The Tensor Square Integral construction uses the mul Support finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedTensorSchwartz.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedTensorSchwartz.lean#L19-L27

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_fc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdelicPureTensorEqProductLocalStatement
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_68.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedTensorSchwartz
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_59.hex_5c.Thm_GlobalTheory_PureFactor_mulSupport_finite
import Theorems.hex_e1.hex_64.Thm_PI_VolStabS_AdmissibleCompactSupport_mulSupport_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr GlobalTheory.AdelicU MeasureTheory
open scoped Matrix ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.TensorSquareIntegral
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.TensorSquareIntegral.mulSupport_finite (φ : ∀ v : Pl F, (κ → Fv F v) → ℂ) (hφ : ∀ᶠ v in Filter.cofinite, φ v = GlobalTheory.RatWeilOp.ind κ v)
    (x : κ → AF F) : (Function.mulSupport fun v : Pl F => φ v (fun i => evFin F v (x i))).Finite := by sorry
