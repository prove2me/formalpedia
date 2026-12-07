-- Prove2me | Theorems.hex_9d.hex_c1.Thm_GlobalTheory_DblLeviExt_dP_eq
-- name    : GlobalTheory.DblLeviExt.dP_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:59:45.220548+00:00
-- url     : https://prove2.me/theorems/9dc15cf1-90cb-5d02-822a-234c74c54225
-- title:
--   Dbl Levi Ext: d P eq
-- statement:
--   The Dbl Levi Ext construction uses the d P eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousExtensionDoubledUnitary.lean#L144-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousExtensionDoubledUnitary.lean#L144-L145

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_4d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousExtensionDoubledUnitary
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
open GlobalTheory GlobalTheory.DblLeviExt
open GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H' : Plane E d d₁}

theorem GlobalTheory.DblLeviExt.dP_eq : dP F H' = Matrix.fromCols (cX (F := F) H') (cQ H') := by sorry
