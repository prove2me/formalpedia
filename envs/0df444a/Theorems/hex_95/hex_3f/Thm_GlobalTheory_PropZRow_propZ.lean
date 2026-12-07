-- Prove2me | Theorems.hex_95.hex_3f.Thm_GlobalTheory_PropZRow_propZ
-- name    : GlobalTheory.PropZRow.propZ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:49:39.903265+00:00
-- url     : https://prove2.me/theorems/953fc1cf-c2c3-575c-94ad-c7ea84af8ce8
-- title:
--   Prop ZRow: prop Z
-- statement:
--   The Prop ZRow construction uses the prop Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PropZStatement.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PropZStatement.lean#L17-L28

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEqStatement
import Definitions.hex_03.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecUnitGenericFibreStatement
import Definitions.hex_06.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSchemeSpecialFibreNonemptyStatement
import Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowerSectionSpecialFibreStatement
import Definitions.hex_78.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOfRegularAtCodimOneStatement
import Definitions.hex_a5.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedSpecialFibreGlobalFieldStatement
import Definitions.hex_51.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSectionExtendsOverFibreStatement
import Definitions.hex_0b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PropZStatement
import Theorems.hex_6a.hex_cd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SpecialFibreUnits_PropZSlope_propZ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.PropZRow

theorem GlobalTheory.PropZRow.propZ : PropZ := by sorry
