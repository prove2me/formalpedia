-- Prove2me | Theorems.hex_4d.hex_8d.Thm_GlobalTheory_IwasawaLineInert_uAt_inv
-- name    : GlobalTheory.IwasawaLineInert.uAt_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:00:39.686481+00:00
-- url     : https://prove2.me/theorems/4d8d5930-23bb-56f8-9a4f-5e453591ba5b
-- title:
--   Iwasawa Line Inert: u At inv
-- statement:
--   The Iwasawa Line Inert construction uses the u At inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonsplitUnipotentFactor.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonsplitUnipotentFactor.lean#L24-L29

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_8a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaNonsplitIsotropicLineStatement
import Definitions.hex_c4.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicEigenlineLocalSplitStatement
import Definitions.hex_83.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitUnipotentFactor
import Theorems.hex_cf.hex_84.Thm_GlobalTheory_InertAvg_uAt_inv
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
open GlobalTheory GlobalTheory.IwasawaLineInert
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.IwasawaLineInert.uAt_inv {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} {v : Pl F} {g : UA σ W.J}
    (hg : g ∈ UAt σ W (evFin F v)) : g⁻¹ ∈ UAt σ W (evFin F v) := by sorry
