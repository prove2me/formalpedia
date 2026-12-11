-- Prove2me | Theorems.hex_d3.hex_7b.Thm_GlobalTheory_CompanLocP_localization_mono
-- name    : GlobalTheory.CompanLocP.localization_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T16:42:51.400322+00:00
-- url     : https://prove2.me/theorems/d37b200b-89bb-528a-8b77-51c6f8f9260f
-- title:
--   Compan Loc P: localization mono
-- statement:
--   The Compan Loc P construction uses the localization mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeLocalizationCompanionLatticeEqOfLocalizatio.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeLocalizationCompanionLatticeEqOfLocalizatio.lean#L21-L25

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeLocalizationCompanionLatticeEqOfLocalizatio
import Theorems.hex_d8.hex_98.Thm_Formalism_L2_DIV_localization_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open Formalism.UG (bc prV)
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanLocP
variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]

theorem GlobalTheory.CompanLocP.localization_mono (p : Ideal R) [p.IsPrime] {M M₁ : Submodule R W} (h : M ≤ M₁) :
    Formalism.HermitianLatticesTheory.localization₂ p M ≤ Formalism.HermitianLatticesTheory.localization₂ p M₁ := by sorry
