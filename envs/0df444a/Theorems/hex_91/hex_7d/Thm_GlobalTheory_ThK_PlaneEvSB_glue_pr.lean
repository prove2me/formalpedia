-- Prove2me | Theorems.hex_91.hex_7d.Thm_GlobalTheory_ThK_PlaneEvSB_glue_pr
-- name    : GlobalTheory.ThK.PlaneEvSB.glue_pr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:14:34.330196+00:00
-- url     : https://prove2.me/theorems/917d7309-616b-5011-bd8d-15755e996949
-- title:
--   Plane Ev SB: glue pr
-- statement:
--   The Plane Ev SB construction uses the glue pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalEvaluationSchwartzBruhatImage.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalEvaluationSchwartzBruhatImage.lean#L40-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEvaluationSchwartzBruhatImage
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEvSB
variable {F : Type} [Field F] [NumberField F] {n d d₁ : ℕ}
variable {R : Type} [TopologicalSpace R] (hd : d = d₁ + 2)

theorem GlobalTheory.ThK.PlaneEvSB.glue_pr (y : Fin n × Fin d → R) : glue hd (pr1 hd y, pr2 hd y) = y := by sorry
