-- Prove2me | Theorems.hex_6d.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_lie_kernel
-- name    : GlobalTheory.CompanionTheory.Ar.LieSeq.lie_kernel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:31.119134+00:00
-- url     : https://prove2.me/theorems/6d37c3a6-8825-5e7e-a76a-2fc66322670e
-- title:
--   Lie Seq: lie kernel
-- statement:
--   The Lie Seq construction uses the lie kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientLattice.lean#L146-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientLattice.lean#L146-L184

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_40.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QQuasiCompact
import Definitions.hex_0e.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermLieBasisStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_ce.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMap
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_91.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModelStatement
import Definitions.hex_f0.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothQ
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_Torus2GammaBijective
import Definitions.hex_df.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieSeq
variable {k : Type} [Field k] {G B K : Over (Sp k)} [GrpObj G] [GrpObj B] [GrpObj K]

theorem GlobalTheory.CompanionTheory.Ar.LieSeq.lie_kernel (i : K ⟶ G) (q : G ⟶ B) [IsMonHom i] [IsMonHom q]
    (ker : IsPullback i (toUnit _) q (η : 𝟙_ _ ⟶ B))
    {LK LG LB : Type} [AddCommGroup LK] [Module k LK] [AddCommGroup LG] [Module k LG] [AddCommGroup LB] [Module k LB]
    (MK : LieModel K (𝟙 _) LK) (MG : LieModel G (𝟙 _) LG) (MB : LieModel B (𝟙 _) LB)
    (di : LK →ₗ[k] LG) (dq : LG →ₗ[k] LB) (hdi : ∀ e, MG.pt (di e) = MK.pt e ≫ i)
    (hdq : ∀ e, MB.pt (dq e) = MG.pt e ≫ q) :
    Function.Injective di ∧ ∀ w, dq w = 0 ↔ w ∈ LinearMap.range di := by sorry
