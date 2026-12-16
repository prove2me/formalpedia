-- Prove2me | Theorems.hex_86.hex_bd.Thm_GlobalTheory_T_torsionLabels_trait_compatible_levels_mul
-- name    : GlobalTheory.T.torsionLabels_trait_compatible_levels_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:58:41.701132+00:00
-- url     : https://prove2.me/theorems/86bd0f99-9019-5d4b-8ac1-3ae71c5ce916
-- title:
--   T: torsion Labels trait compatible levels mul
-- statement:
--   The T construction uses the torsion Labels trait compatible levels mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionLabelsTraitCompatibleLevelsMulStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionLabelsTraitCompatibleLevelsMulStatement.lean#L15-L16

import Mathlib
import Definitions.hex_e3.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsTraitCompatibleLevelsMul
import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
import Definitions.hex_a7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabTors
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsTraitCompatibleLevelsMulStatement
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.torsionLabels_trait_compatible_levels_mul : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (lab : Labels D.toPre A), OneTrait D.toPre A lab → ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → ∀ (p : QkPt D.toPre (Kb R) k) (q : QkPt D.toPre (Kb R) (k * d)), q.y = d • p.y → q.g = p.g → lab (k * d) q = lab k p := by sorry
