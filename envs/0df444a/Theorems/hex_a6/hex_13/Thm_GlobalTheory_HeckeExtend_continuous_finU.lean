-- Prove2me | Theorems.hex_a6.hex_13.Thm_GlobalTheory_HeckeExtend_continuous_finU
-- name    : GlobalTheory.HeckeExtend.continuous_finU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:16:02.894467+00:00
-- url     : https://prove2.me/theorems/a6132e54-e01a-56f9-a34a-009c644d1fb0
-- title:
--   Hecke Extend: continuous fin U
-- statement:
--   The Hecke Extend construction uses the continuous fin U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCongruenceKernelIdeleCharacterTrivialAtInf.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCongruenceKernelIdeleCharacterTrivialAtInf.lean#L17-L18

import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceKernelIdeleCharacterTrivialAtInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
noncomputable section
open GlobalTheory GlobalTheory.HeckeExtend
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.HeckeExtend.continuous_finU : Continuous (finU F) := by sorry
