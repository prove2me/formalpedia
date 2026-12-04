-- Prove2me | Theorems.hex_8e.hex_bb.Thm_GlobalTheory_HeisThetaF_smul_eq_zero_of_infPartF
-- name    : GlobalTheory.HeisThetaF.smul_eq_zero_of_infPartF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:32:47.079579+00:00
-- url     : https://prove2.me/theorems/8ebbe2fa-e959-523c-8006-8f93841e7106
-- title:
--   Heis Theta F: smul eq zero of inf Part F
-- statement:
--   The Heis Theta F construction uses the smul eq zero of inf Part F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFunctionHeisenbergInvariant.lean#L63-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFunctionHeisenbergInvariant.lean#L63-L79

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.HeisThetaF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HeisThetaF.smul_eq_zero_of_infPartF {z : AEF F E} (hz : infPartF F E z = 0) : (pairA F 1 0) • z = 0 := by sorry
