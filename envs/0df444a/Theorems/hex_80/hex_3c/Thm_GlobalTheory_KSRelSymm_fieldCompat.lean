-- Prove2me | Theorems.hex_80.hex_3c.Thm_GlobalTheory_KSRelSymm_fieldCompat
-- name    : GlobalTheory.KSRelSymm.fieldCompat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:35:45.982869+00:00
-- url     : https://prove2.me/theorems/803c79b9-3d5d-5407-ad9e-2211aebd23db
-- title:
--   KSRel Symm: field Compat
-- statement:
--   The KSRel Symm construction uses the field Compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerRelationMatrixSymmetricLocalDomain.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerRelationMatrixSymmetricLocalDomain.lean#L28-L28

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSymmOfKsCoc
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LogDerivativePrincipalPolarisationIndependent
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_79.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubePolAbelianScheme
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_7a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallField
import Definitions.hex_91.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudTorusWeightZeroInvariantFieldCoeffs
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_ee.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvFieldBaseChange
import Definitions.hex_3c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKsCocOfKsRel
import Definitions.hex_22.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerRelationMatrixSymmetricLocalDomain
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KSRelSymm

theorem GlobalTheory.KSRelSymm.fieldCompat : ∀ {R : Type} [CommRing R] {K : Type} [Field K] (x₀ : R →+* K) {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {A : Over (Sp K)} [GrpObj A] [IsCommMonObj A] (m : A.left ⟶ G.left), IsGrpPullback A G (spMap x₀) m → ∀ (w : TanM (𝟙 (Sp R)) G) (e : Fld G.left), IsInv G w e → ∀ (v : epsR K ⟶ A), IsTangent v → v.left ≫ m = spMap (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR x₀) ≫ (tv w).left → ∀ (dd : ∀ O : A.left.Opens, Γ(A.left, O) → Γ(A.left, O)), GlobalTheory.KS.IsInvDer v dd → ∀ (O : G.left.Opens) (f : Γ(G.left, O)), dd (m ⁻¹ᵁ O) ((m.app O).hom f) = pbT m (e O f) (m ⁻¹ᵁ O) := by sorry
