-- Prove2me | Theorems.hex_7c.hex_52.Thm_GlobalTheory_ZH_TorusFibre_exists_good
-- name    : GlobalTheory.ZH.TorusFibre.exists_good
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:27:07.291808+00:00
-- url     : https://prove2.me/theorems/7c52f2a3-6d71-58f3-9d55-5b277cdb9f64
-- title:
--   Torus Fibre: exists good
-- statement:
--   The Torus Fibre construction uses the exists good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/ExistsMultiplicativeGroup.lean#L91-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/ExistsMultiplicativeGroup.lean#L91-L140

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_LocTrivOfRetraction
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CoeffSymmSum
import Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsMultiplicativeGroup
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.TorusFibre
variable {k : Type} [Field k]

theorem GlobalTheory.ZH.TorusFibre.exists_good (E : SplitExt (Sp k)) (G : Over (Sp k)) [GrpObj G] [IsCommMonObj G] (D : E.GtDatum G)
    [IsIso E.B.hom] (ha : IsAffine E.B.left) (j : E.ChartIdx) (hj : ⊤ ≤ E.chart j) (N : ℕ)
    (q : QuadraticMap ℤ E.X ℝ) (hq : Filter.Tendsto q Filter.cofinite Filter.atTop)
    (J : Type) [Fintype J] (c : E.X → J) (hc : Function.Surjective c)
    (hcl : ∀ α β, c α = c β ↔ ∃ m, α = β + N • m) :
    ∃ (cls : J → E.X) (F : J → ((trivPre E G D ha j hj).H 1).Sec),
      (∀ i, c (cls i) = i) ∧ (trivPre E G D ha j hj).Good N q cls F := by sorry
