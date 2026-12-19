-- Prove2me | Theorems.hex_4e.hex_20.Thm_UpperTheory_V_Af_Gk_hermEx_of
-- name    : UpperTheory.V.Af.Gk.hermEx_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:11:23.840836+00:00
-- url     : https://prove2.me/theorems/4e20ad8d-0a49-53fd-8265-e8b5b12e41dc
-- title:
--   Gk: herm Ex of
-- statement:
--   The Gk construction uses the herm Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/IsHermOfInner.lean#L31-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/IsHermOfInner.lean#L31-L60

import Mathlib
import Definitions.hex_9a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_HasPairingOfHerm
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_99.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_IsHermOfInner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory UpperTheory.V.TR GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.UnitaryAdmissible
attribute [local instance 100] LieRing.ofAssociativeRing
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Gk

theorem UpperTheory.V.Af.Gk.hermEx_of (h1 : ToFound) (h2 : LieMatch) : HermEx := by sorry
