-- Prove2me | Theorems.hex_d5.hex_d3.Thm_GroundTheory_Global_CyclotomicSymbol_cycSymbol_mk
-- name    : GroundTheory.Global.CyclotomicSymbol.cycSymbol_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:12:18.594754+00:00
-- url     : https://prove2.me/theorems/d5d3b49b-19a4-522f-87ba-e3982e680a7f
-- title:
--   Cyclotomic Symbol: cyc Symbol mk
-- statement:
--   The Cyclotomic Symbol construction uses the cyc Symbol mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L90-L93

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
variable (K : FiniteSubfield)

theorem GroundTheory.Global.CyclotomicSymbol.cycSymbol_mk (x : IdeleGroup K.1) :
    cycSymbol K (IdeleClassGroup.mk K.1 x) =
      reciprocityMap (IdeleClassGroup.mk ℚ (ideleNorm ℚ K.1 x)) := by sorry
