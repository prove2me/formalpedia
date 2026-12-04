-- Prove2me | Theorems.hex_5d.hex_74.Thm_GlobalTheory_Cofactor_isOpen_intPts
-- name    : GlobalTheory.Cofactor.isOpen_intPts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:45:49.749716+00:00
-- url     : https://prove2.me/theorems/5d74908a-11bd-524f-8e91-82353a5d44bd
-- title:
--   Cofactor: is Open int Pts
-- statement:
--   The Cofactor construction uses the is Open int Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodicMeasurableSchwartzBound.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodicMeasurableSchwartzBound.lean#L77-L79

import Mathlib
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_e8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodicMeasurableSchwartzBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open IsDedekindDomain NumberField MeasureTheory
open GlobalTheory.WeilM GlobalTheory.AdelicU
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical Topology ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Cofactor
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.Cofactor.isOpen_intPts (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) : IsOpen (intPts κ v) := by sorry
