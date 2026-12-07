-- Prove2me | Theorems.hex_59.hex_53.Thm_GlobalTheory_T_crystallinePoints_saturatedOrdinaryIdeal_artinian
-- name    : GlobalTheory.T.crystallinePoints_saturatedOrdinaryIdeal_artinian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:03:55.536998+00:00
-- url     : https://prove2.me/theorems/595373a6-fe6e-5dc8-9b13-62162416708f
-- title:
--   T: crystalline Points saturated Ordinary Ideal artinian
-- statement:
--   The T construction uses the crystalline Points saturated Ordinary Ideal artinian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/CrystallinePointsSaturatedOrdinaryIdealArtinianStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/CrystallinePointsSaturatedOrdinaryIdealArtinianStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f1.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallinePointsSaturatedOrdinaryIdealArtinian
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_36.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallinePointsSaturatedOrdinaryIdealArtinianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.crystallinePoints_saturatedOrdinaryIdeal_artinian : LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ), GlobalTheory.OrdLoc.CrPts D U (GlobalTheory.OrdLoc.IY D U) := by sorry
