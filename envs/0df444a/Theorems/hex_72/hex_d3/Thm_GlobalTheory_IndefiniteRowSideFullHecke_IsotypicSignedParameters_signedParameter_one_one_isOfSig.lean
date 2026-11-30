-- Prove2me | Theorems.hex_72.hex_d3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_signedParameter_one_one_isOfSig
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters.signedParameter_one_one_isOfSig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:39:18.907442+00:00
-- url     : https://prove2.me/theorems/72d3d924-1fe0-5ed7-a97e-a0ba96fdeaae
-- title:
--   Isotypic Signed Parameters: signed Parameter one one is Of Sig
-- statement:
--   The Isotypic Signed Parameters construction uses the signed Parameter one one is Of Sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/IsotypicSignedParameters.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/IsotypicSignedParameters.lean#L73-L74

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters

theorem GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters.signedParameter_one_one_isOfSig : signedParameterU11.IsOfSig 1 1 := by sorry
