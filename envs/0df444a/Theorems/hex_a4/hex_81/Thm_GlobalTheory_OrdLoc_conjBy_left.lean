-- Prove2me | Theorems.hex_a4.hex_81.Thm_GlobalTheory_OrdLoc_conjBy_left
-- name    : GlobalTheory.OrdLoc.conjBy_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:46:29.104693+00:00
-- url     : https://prove2.me/theorems/a481b4fb-bf9e-570b-813d-86f4577a6e2b
-- title:
--   Ord Loc: conj By left
-- statement:
--   The Ord Loc construction uses the conj By left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/OrdinaryIdealSaturatorsConjInvariant.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/OrdinaryIdealSaturatorsConjInvariant.lean#L10-L14

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_0d.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_GaloisSubgroupLBasicProperties
import Definitions.hex_6c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ChosenFrobeniusIsFrobenius
import Definitions.hex_30.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdinaryIdealSaturatorsConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLoc

theorem GlobalTheory.OrdLoc.conjBy_left {G C : Type} [Group G] [CommRing C] (h : GL (Fin 3) C) (r : G →* GG 3 C) (g : G)
    (hg : (r g).right = 1) : (conjBy h r g).left = h * (r g).left * h⁻¹ := by sorry
