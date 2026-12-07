-- Prove2me | Theorems.hex_64.hex_99.Thm_GlobalTheory_InertUnitOrb_isIntegral_iff_of_mulVec
-- name    : GlobalTheory.InertUnitOrb.isIntegral_iff_of_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:40:48.521609+00:00
-- url     : https://prove2.me/theorems/64994c76-45e3-56af-b2f9-5a6d6931cb2c
-- title:
--   Inert Unit Orb: is Integral iff of mul Vec
-- statement:
--   The Inert Unit Orb construction uses the is Integral iff of mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactPartCentralizerIffIntegralUnitsOfModel.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactPartCentralizerIffIntegralUnitsOfModel.lean#L18-L29

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_55.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKappaOrbitalUnitEqSignedLatticeSumImpo
import Definitions.hex_08.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLat
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersIffBoundedEntriesStatement
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralMatrixIffBoundedPowersStatement
import Definitions.hex_14.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactPartCentralizerIffIntegralUnitsOfModel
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
open GlobalTheory GlobalTheory.InertUnitOrb

theorem GlobalTheory.InertUnitOrb.isIntegral_iff_of_mulVec {K : UQ} (B : InvAlg K) {n : ℕ} (ψ : B.A ≃ₗ[K.E] (Fin n → K.E)) (a : B.A)
    (M : Matrix (Fin n) (Fin n) K.E) (h : ∀ y, ψ (a * y) = M *ᵥ ψ y) : IsIntegral K.O a ↔ IsIntegral K.O M := by sorry
