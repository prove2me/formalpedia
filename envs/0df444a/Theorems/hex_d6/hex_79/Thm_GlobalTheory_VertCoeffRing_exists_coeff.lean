-- Prove2me | Theorems.hex_d6.hex_79.Thm_GlobalTheory_VertCoeffRing_exists_coeff
-- name    : GlobalTheory.VertCoeffRing.exists_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:14:56.264807+00:00
-- url     : https://prove2.me/theorems/d67935b9-57f0-514f-8a3d-d7e7185344ba
-- title:
--   Vert Coeff Ring: exists coeff
-- statement:
--   The Vert Coeff Ring construction uses the exists coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantFieldCoefficientsOfLinearVectorFi.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantFieldCoefficientsOfLinearVectorFi.lean#L58-L68

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsBasisVerticalDerivations
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_af.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TvELeft
import Definitions.hex_3a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieBasisDualPointsOfTangentModuleBasisStatement
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueAtInvariantFieldTranslateSqZeroStatement
import Definitions.hex_31.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLieBasisCoeffsOfDerivationAffineOpenStatement
import Definitions.hex_6c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldCoeffsGluedFromAffineOpensStatement
import Definitions.hex_6f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantFieldCoefficientsOfLinearVectorFi
import Theorems.hex_ce.hex_90.Thm_GlobalTheory_ExpansionValueZero_exists_coeff
import Theorems.hex_2a.hex_37.Thm_GlobalTheory_KS_Cocycle_rsT_add
import Theorems.hex_34.hex_a2.Thm_GlobalTheory_KS_Square_rsT_add
import Theorems.hex_d9.hex_e3.Thm_GlobalTheory_KS_Square_rsT_mul
import Theorems.hex_39.hex_eb.Thm_GlobalTheory_KS_rsT_add
import Theorems.hex_fd.hex_bd.Thm_GlobalTheory_KS_rsT_mul
import Theorems.hex_cd.hex_1d.Thm_GlobalTheory_KS_rsT_zero
import Theorems.hex_bb.hex_41.Thm_GlobalTheory_LevelExpansion_exists_coeff
import Theorems.hex_35.hex_f5.Thm_GlobalTheory_PushInv_exists_coeff
import Theorems.hex_c2.hex_d6.Thm_GlobalTheory_RaisedAmple_exists_coeff
import Theorems.hex_cd.hex_d9.Thm_GlobalTheory_VertCoeffGlue_exists_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.VertCoeffRing
open GlobalTheory.TangentOrigin
open GlobalTheory.KS (rsT_add rsT_mul rsT_zero)
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]

theorem GlobalTheory.VertCoeffRing.exists_coeff : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], Smooth G.hom →
    ∀ (n : ℕ) (v : Module.Basis (Fin n) R (TanM (𝟙 (Sp R)) G)) (dd : Fin n → Fld G.left), (∀ a, IsInv G (v a) (dd a)) →
    ∀ (W : G.left.Opens) (δ : Fld G.left), IsField W δ → (∀ O, O ≤ W → ∀ r, δ O (constFn G.hom O r) = 0) →
    ∃ c : Fin n → Γ(G.left, W), ∀ O, O ≤ W → ∀ f, δ O f = ∑ a, rsT (c a) O * dd a O f := by sorry
