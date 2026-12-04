-- Prove2me | Theorems.hex_8b.hex_05.Thm_GroundTheory_Global_CyclotomicSymbol_cycRestrict_eq_of_forall_agreesOn
-- name    : GroundTheory.Global.CyclotomicSymbol.cycRestrict_eq_of_forall_agreesOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:10:36.361668+00:00
-- url     : https://prove2.me/theorems/8b058dbe-3571-5b16-917d-51aba8979583
-- title:
--   Cyclotomic Symbol: cyc Restrict eq of forall agrees On
-- statement:
--   The Cyclotomic Symbol construction uses the cyc Restrict eq of forall agrees On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L49-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L49-L62

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic

theorem GroundTheory.Global.CyclotomicSymbol.cycRestrict_eq_of_forall_agreesOn {g : ℚ̄ ≃ₐ[ℚ] ℚ̄} {τ : maxCyclotomic ≃ₐ[ℚ] maxCyclotomic}
    (h : ∀ m, AgreesOn m g τ) : cycRestrict g = τ := by sorry
