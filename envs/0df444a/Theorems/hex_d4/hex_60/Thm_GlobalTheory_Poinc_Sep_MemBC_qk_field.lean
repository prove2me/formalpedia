-- Prove2me | Theorems.hex_d4.hex_60.Thm_GlobalTheory_Poinc_Sep_MemBC_qk_field
-- name    : GlobalTheory.Poinc.Sep.MemBC.qk_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:04:10.312436+00:00
-- url     : https://prove2.me/theorems/d46036e9-62d5-562f-ba14-075c33cfb43b
-- title:
--   Mem BC: qk field
-- statement:
--   The Mem BC construction uses the qk field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemberBaseChangeInjectiveLocalCompleteNormal.lean#L158-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemberBaseChangeInjectiveLocalCompleteNormal.lean#L158-L179

import Mathlib
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZHAbove
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPelUnifPsiCoord
import Definitions.hex_f0.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointsCarryCommonFlagSpectrumMapFieldExt
import Definitions.hex_78.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UwRQeIsNsmul
import Definitions.hex_1e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackUniformisationEndomorphismCommGenericFStatement
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsPullbackUniformisationCommonFieldStatement
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemberBaseChangeInjectiveLocalCompleteNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.MemBC
open GlobalTheory.ArcPull

theorem GlobalTheory.Poinc.Sep.MemBC.qk_field {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] (hV : IsCN V) {D : DegData V (maximalIdeal V)}
    {A : PolAV (Spec (CommRingCat.of (FractionRing V)))} {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
    (hG : IsSemiAbelian G) (U : Unif (maximalIdeal V) D A G) (k : ℕ) (hk : 1 ≤ k)
    (p : QkPt D.toPre (AlgebraicClosure (FractionRing V)) k) (x : TFK (R := V) (AlgebraicClosure (FractionRing V)) ⟶ A.A)
    (hx : QkToAkU U.toUnifPre (AlgebraicClosure (FractionRing V)) k p x) (F' : Type) [Field F'] [IsAlgClosed F']
    [Algebra (FractionRing V) F'] (σ : AlgebraicClosure (FractionRing V) →ₐ[FractionRing V] F') :
    ∃ (p₁ : QkPt D.toPre F' k) (x₁ : TFK (R := V) F' ⟶ A.A), p₁.y = p.y ∧ x₁.left = spMap σ.toRingHom ≫ x.left ∧
      QkToAkU U.toUnifPre F' k p₁ x₁ := by sorry
