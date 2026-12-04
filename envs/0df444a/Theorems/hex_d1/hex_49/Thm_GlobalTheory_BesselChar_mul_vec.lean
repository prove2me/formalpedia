-- Prove2me | Theorems.hex_d1.hex_49.Thm_GlobalTheory_BesselChar_mul_vec
-- name    : GlobalTheory.BesselChar.mul_vec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:02:51.001478+00:00
-- url     : https://prove2.me/theorems/d1499710-f5b0-59ab-81dc-ee4609e57002
-- title:
--   Bessel Char: mul vec
-- statement:
--   The Bessel Char construction uses the mul vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BesselCharacterGenericCharacterLaws.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BesselCharacterGenericCharacterLaws.lean#L45-L51

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {R : Type} [CommRing R] {n ρ : ℕ}

theorem GlobalTheory.BesselChar.mul_vec {E : Matrix (Fin n) (Fin ρ) R} {M M' : Matrix (Fin n) (Fin n) R} {T : Matrix (Fin ρ) (Fin ρ) R}
    {y : Fin n → R} {a a' : Fin ρ → R}
    (h : M * E = E + E * T) (ha : M *ᵥ y = y + E *ᵥ a) (ha' : M' *ᵥ y = y + E *ᵥ a') :
    (M * M') *ᵥ y = y + E *ᵥ (a + a' + T *ᵥ a') := by sorry
