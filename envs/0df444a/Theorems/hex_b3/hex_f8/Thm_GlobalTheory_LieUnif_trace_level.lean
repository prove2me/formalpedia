-- Prove2me | Theorems.hex_b3.hex_f8.Thm_GlobalTheory_LieUnif_trace_level
-- name    : GlobalTheory.LieUnif.trace_level
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:21:03.279775+00:00
-- url     : https://prove2.me/theorems/b3f8e40a-fe1b-5212-9256-2230d3c2e7b5
-- title:
--   Lie Unif: trace level
-- statement:
--   The Lie Unif construction uses the trace level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenericLieMultiplicitiesUniformisedGroup.lean#L118-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenericLieMultiplicitiesUniformisedGroup.lean#L118-L139

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEqSmulOne
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_c4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericLieMultiplicitiesUniformisedGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieUnif
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Serre GlobalTheory.EigenSplit Matrix
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts)
open scoped CategoryTheory.Obj

theorem GlobalTheory.LieUnif.trace_level {A O : Type} [CommRing A] [IsLocalRing A] [CommRing O] {K G B : Over (Sp A)} [GrpObj K] [GrpObj G]
    [GrpObj B] [IsCommMonObj K] [IsCommMonObj G] [IsCommMonObj B] {aK : OAct O K} {aG : OAct O G} {aB : OAct O B}
    {i : K ⟶ G} {q : G ⟶ B} (hi : IsLinearHom aK aG i) (hq : IsLinearHom aG aB q)
    (hk : IsPullback i (toUnit K) q η[B]) [Smooth q.left] {r g h : ℕ} {vK : Fin r → (epsR A ⟶ K)}
    {vG : Fin g → (epsR A ⟶ G)} {vB : Fin h → (epsR A ⟶ B)} (hvK : IsLieBasis vK) (hvG : IsLieBasis vG)
    (hvB : IsLieBasis vB) (x : O) (MK : Matrix (Fin r) (Fin r) A) (MG : Matrix (Fin g) (Fin g) A)
    (MB : Matrix (Fin h) (Fin h) A) (hMK : ∀ c, prodPts (c ᵥ* MK) vK = prodPts c vK ≫ aK.act x)
    (hMG : ∀ c, prodPts (c ᵥ* MG) vG = prodPts c vG ≫ aG.act x)
    (hMB : ∀ c, prodPts (c ᵥ* MB) vB = prodPts c vB ≫ aB.act x) :
    MG.trace = MK.trace + MB.trace := by sorry
