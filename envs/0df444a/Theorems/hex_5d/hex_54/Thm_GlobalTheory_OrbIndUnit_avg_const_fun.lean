-- Prove2me | Theorems.hex_5d.hex_54.Thm_GlobalTheory_OrbIndUnit_avg_const_fun
-- name    : GlobalTheory.OrbIndUnit.avg_const_fun
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:42:26.295692+00:00
-- url     : https://prove2.me/theorems/5d54f89e-567a-551a-810b-91f7d1e69d0e
-- title:
--   Orb Ind Unit: avg const fun
-- statement:
--   The Orb Ind Unit construction uses the avg const fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralIndicatorEqFinsumRelIndex.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralIndicatorEqFinsumRelIndex.lean#L13-L21

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_55.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKappaOrbitalUnitEqSignedLatticeSumImpo
import Definitions.hex_08.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLat
import Definitions.hex_db.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralIndicatorEqFinsumRelIndex
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.UnitLemma GlobalTheory.InertUnitOrb
open GlobalTheory GlobalTheory.OrbIndUnit

theorem GlobalTheory.OrbIndUnit.avg_const_fun {H : Type} [Group H] (c : ℂ) : avg (fun _ : H => c) = c := by sorry
