-- Prove2me | Theorems.hex_b0.hex_be.Thm_GlobalTheory_ThK_EvAt0_PolD_at_mul_right
-- name    : GlobalTheory.ThK.EvAt0.PolD.at_mul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:22:03.808382+00:00
-- url     : https://prove2.me/theorems/b0be03ab-0cc4-531f-a930-2846e6939fcb
-- title:
--   Pol D: at mul right
-- statement:
--   The Pol D construction uses the at mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralLatticeLAdicCongruence.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralLatticeLAdicCongruence.lean#L19-L22

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeIncInf
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHasTemperateGrowth
import Definitions.hex_b2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneModelRestrictionCompatible
import Definitions.hex_39.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralLatticeLAdicCongruence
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.EvAt0
open GlobalTheory.ThK.EvAt0.PolD
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvAt0 GlobalTheory.ThK.EvAt0.PolD
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.EvAt0.PolD.at_mul_right {n d d₁ : ℕ} {u : Matrix (Fin n) (Fin d₁) (AE F E)} (hu : At (evI F) u)
    (A : Matrix (Fin d₁) (Fin d) (AE F E)) : At (evI F) (u * A) := by sorry
