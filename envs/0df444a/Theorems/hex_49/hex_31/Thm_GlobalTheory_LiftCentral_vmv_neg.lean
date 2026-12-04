-- Prove2me | Theorems.hex_49.hex_31.Thm_GlobalTheory_LiftCentral_vmv_neg
-- name    : GlobalTheory.LiftCentral.vmv_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:30:16.511094+00:00
-- url     : https://prove2.me/theorems/49318bf8-1648-50e9-9cc4-656b5ab541f6
-- title:
--   Lift Central: vmv neg
-- statement:
--   The Lift Central construction uses the vmv neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergCenterExists.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergCenterExists.lean#L32-L33

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_f1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergCenterExists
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.LiftCentral
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.LiftCentral.vmv_neg (a b : n → R) : Matrix.vecMulVec a (-b) = -Matrix.vecMulVec a b := by sorry
