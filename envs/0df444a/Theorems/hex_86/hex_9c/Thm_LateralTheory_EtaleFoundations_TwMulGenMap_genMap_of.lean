-- Prove2me | Theorems.hex_86.hex_9c.Thm_LateralTheory_EtaleFoundations_TwMulGenMap_genMap_of
-- name    : LateralTheory.EtaleFoundations.TwMulGenMap.genMap_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:54:11.886974+00:00
-- url     : https://prove2.me/theorems/869c6d70-7a4e-56a8-9382-f90870c0802a
-- title:
--   Tw Mul Gen Map: gen Map of
-- statement:
--   The Tw Mul Gen Map construction uses the gen Map of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistMultiplicationGeneratorMapOfSectio.lean#L29-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistMultiplicationGeneratorMapOfSectio.lean#L29-L50

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_9d.hex_9b.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistTensorIsoOfGeneratorMapIso
import Definitions.hex_3f.hex_a1.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistMultiplicationGeneratorMapOfSectio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwMulGenMap
open LateralTheory.EtaleFoundations.TwMulPf

theorem LateralTheory.EtaleFoundations.TwMulGenMap.genMap_of (h : twSec) : LateralTheory.EtaleFoundations.EtaleTateTwistGeneratorCompatibleMapExists := by sorry
