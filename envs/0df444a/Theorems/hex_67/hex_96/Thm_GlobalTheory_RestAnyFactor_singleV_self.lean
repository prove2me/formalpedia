-- Prove2me | Theorems.hex_67.hex_96.Thm_GlobalTheory_RestAnyFactor_singleV_self
-- name    : GlobalTheory.RestAnyFactor.singleV_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T22:54:53.815783+00:00
-- url     : https://prove2.me/theorems/6796d635-85a0-5054-870a-9ecc088fa20c
-- title:
--   Rest Any Factor: single V self
-- statement:
--   The Rest Any Factor construction uses the single V self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSingleV.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSingleV.lean#L16-L19

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSingleV
import Theorems.hex_65.hex_09.Thm_GlobalTheory_StdDual_singleV_self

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
open scoped RestrictedProduct
noncomputable section
open GlobalTheory GlobalTheory.RestAnyFactor
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.RestAnyFactor.singleV_self (v : Pl F) (t : Fv F v) : (singleV F v t) v = t := by sorry
