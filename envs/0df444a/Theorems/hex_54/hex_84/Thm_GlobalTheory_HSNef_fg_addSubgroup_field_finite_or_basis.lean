-- Prove2me | Theorems.hex_54.hex_84.Thm_GlobalTheory_HSNef_fg_addSubgroup_field_finite_or_basis
-- name    : GlobalTheory.HSNef.fg_addSubgroup_field_finite_or_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:01:32.459853+00:00
-- url     : https://prove2.me/theorems/5484dcc4-9621-5da7-8fef-35d852240e71
-- title:
--   HSNef: fg add Subgroup field finite or basis
-- statement:
--   The HSNef construction uses the fg add Subgroup field finite or basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermLineBundlePairSectionBallFinite.lean#L13-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermLineBundlePairSectionBallFinite.lean#L13-L42

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_42.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffBoundOfLinearIndependentSectionsStatement
import Definitions.hex_55.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairSectionsFgOfProjArithVarietyStatement
import Definitions.hex_4c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairSectionBallFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
open GlobalTheory GlobalTheory.HSNef

theorem GlobalTheory.HSNef.fg_addSubgroup_field_finite_or_basis {K : Type} [Field K] (H : AddSubgroup K) (hH : H.FG) :
    (H : Set K).Finite ∨ ∃ (r : ℕ) (f : Fin r → K), (∀ j, f j ∈ H) ∧ LinearIndependent ℤ f ∧
      ∀ x ∈ H, ∃ c : Fin r → ℤ, x = ∑ j, c j • f j := by sorry
