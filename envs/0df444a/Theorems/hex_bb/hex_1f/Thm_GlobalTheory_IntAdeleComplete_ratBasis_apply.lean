-- Prove2me | Theorems.hex_bb.hex_1f.Thm_GlobalTheory_IntAdeleComplete_ratBasis_apply
-- name    : GlobalTheory.IntAdeleComplete.ratBasis_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:08:31.156475+00:00
-- url     : https://prove2.me/theorems/bb1f20f4-0f29-534f-9dc0-75b1e1f1fb97
-- title:
--   Int Adele Complete: rat Basis apply
-- statement:
--   The Int Adele Complete construction uses the rat Basis apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmFiniteAdeleIntegralSeparatedComplete.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmFiniteAdeleIntegralSeparatedComplete.lean#L25-L27

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleIntegralSeparatedComplete
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IntAdeleComplete
open Formalism.UG Formalism.UG.P
variable {E : Type} [Field E] [NumberField E]
local notation "𝔸" => FiniteAdeleRing (𝓞 ℚ) ℚ
local notation "𝒮" => tensInt (F := ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ) (intOE E) (intAd ℚ)

theorem GlobalTheory.IntAdeleComplete.ratBasis_apply (j : Fin (Module.finrank ℤ (𝓞 E))) :
    ratBasis E j = algebraMap (𝓞 E) E (Module.finBasis ℤ (𝓞 E) j) := by sorry
