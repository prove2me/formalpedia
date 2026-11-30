-- Prove2me | Theorems.hex_ac.hex_ce.Thm_GroundTheory_Global_RationalSymbol_reciprocityMap_surjective
-- name    : GroundTheory.Global.RationalSymbol.reciprocityMap_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T12:55:34.138821+00:00
-- url     : https://prove2.me/theorems/accea1e6-4d81-5a8a-8ae0-ec4a122d253c
-- title:
--   Rational Symbol: reciprocity Map surjective
-- statement:
--   The Rational Symbol construction uses the reciprocity Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalCyclotomic.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalCyclotomic.lean#L101-L105

import Mathlib
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_75.hex_5d.Def_GroundTheory_GlobalFields_CyclotomicCharacters_ProfinitePadic
import Definitions.hex_c7.hex_e9.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalCyclotomic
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
open IsDedekindDomain NumberField IdeleGroup IntermediateField
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.RationalSymbol
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ

theorem GroundTheory.Global.RationalSymbol.reciprocityMap_surjective : Function.Surjective reciprocityMap := by sorry
