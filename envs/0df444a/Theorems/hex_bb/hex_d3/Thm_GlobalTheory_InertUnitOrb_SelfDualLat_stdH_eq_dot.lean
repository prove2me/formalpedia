-- Prove2me | Theorems.hex_bb.hex_d3.Thm_GlobalTheory_InertUnitOrb_SelfDualLat_stdH_eq_dot
-- name    : GlobalTheory.InertUnitOrb.SelfDualLat.stdH_eq_dot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:43:42.321259+00:00
-- url     : https://prove2.me/theorems/bbd35d5b-61c0-5866-b6ad-987b00cdf837
-- title:
--   Self Dual Lat: std H eq dot
-- statement:
--   The Self Dual Lat construction uses the std H eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLatticeIsLatticeSelfDualHermitianModel.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLatticeIsLatticeSelfDualHermitianModel.lean#L15-L16

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_55.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKappaOrbitalUnitEqSignedLatticeSumImpo
import Definitions.hex_08.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLat
import Definitions.hex_cc.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLatticeIsLatticeSelfDualHermitianModel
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
noncomputable section
open GlobalTheory GlobalTheory.InertUnitOrb GlobalTheory.InertUnitOrb.SelfDualLat

theorem GlobalTheory.InertUnitOrb.SelfDualLat.stdH_eq_dot (K : UQ) {n : ℕ} (a b : Fin n → K.E) :
    stdH K n a b = a ⬝ᵥ (fun k => K.c (b k)) := by sorry
