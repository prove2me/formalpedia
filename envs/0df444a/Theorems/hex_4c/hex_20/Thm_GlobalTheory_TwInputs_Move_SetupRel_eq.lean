-- Prove2me | Theorems.hex_4c.hex_20.Thm_GlobalTheory_TwInputs_Move_SetupRel_eq
-- name    : GlobalTheory.TwInputs.Move.SetupRel.eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T06:22:08.819073+00:00
-- url     : https://prove2.me/theorems/4c20b60b-e8dd-5d8a-bf4a-f35fc46fa171
-- title:
--   Setup Rel: eq
-- statement:
--   The Setup Rel construction uses the eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsClassSystem.lean#L241-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsClassSystem.lean#L241-L254

import Mathlib
import Definitions.hex_75.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSetup
import Definitions.hex_78.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClassSystem
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_6e.hex_d5.Thm_GlobalTheory_SeriesTie_HeckeTie_eq
import Theorems.hex_8c.hex_16.Thm_GlobalTheory_TwInputs_Move_SameBase_eq
import Theorems.hex_90.hex_4e.Thm_GlobalTheory_TwInputs_Move_SameData_eq
import Theorems.hex_d4.hex_b0.Thm_GlobalTheory_TwInputs_Move_SameTwist_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
variable {D D' : D7}

theorem GlobalTheory.TwInputs.Move.SetupRel.eq {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {ρ ρ' : Setup X} (r : SetupRel ρ ρ') :
    ρ = ρ' := by sorry
