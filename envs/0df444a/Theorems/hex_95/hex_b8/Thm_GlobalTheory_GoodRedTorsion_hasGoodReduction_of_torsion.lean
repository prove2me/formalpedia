-- Prove2me | Theorems.hex_95.hex_b8.Thm_GlobalTheory_GoodRedTorsion_hasGoodReduction_of_torsion
-- name    : GlobalTheory.GoodRedTorsion.hasGoodReduction_of_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:49:44.846482+00:00
-- url     : https://prove2.me/theorems/95b87313-ce59-5124-90a4-ef92de9cadda
-- title:
--   Good Red Torsion: has Good Reduction of torsion
-- statement:
--   The Good Red Torsion construction uses the has Good Reduction of torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGoodReductionOfManyRationalTorsionPoints.lean#L85-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGoodReductionOfManyRationalTorsionPoints.lean#L85-L168

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_de.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeutralGroupModel
import Definitions.hex_e0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOneOfPowOfClosedPoint
import Definitions.hex_94.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianReductionAlongIsogenyStrictHenselian
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_6c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfSmConnOfIsProperStatement
import Definitions.hex_94.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAbelianVarietyTorsionSepClosedStatement
import Definitions.hex_4f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperOfInfinitelyManyLargeTorsionCountsStatement
import Definitions.hex_be.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIsProjectiveOverRingByChartsStatement
import Definitions.hex_9c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperSmoothConnGroupSchemeDvrOfProperFibresStatement
import Definitions.hex_0a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGoodReductionOfManyRationalTorsionPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodRedTorsion

theorem GlobalTheory.GoodRedTorsion.hasGoodReduction_of_torsion : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K], GlobalTheory.SS.SH R K → ∀ (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A → ∀ g : ℕ, SmoothOfRelativeDimension g A.hom → {m : ℕ | (m : ResidueField R) ≠ 0 ∧ Nat.card {x : 𝟙_ (Over (Sp K)) ⟶ A // x ^ m = 1} = m ^ (2 * g)}.Infinite → HasGoodReduction R K A := by sorry
