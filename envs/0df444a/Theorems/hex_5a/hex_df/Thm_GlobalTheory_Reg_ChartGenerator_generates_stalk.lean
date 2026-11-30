-- Prove2me | Theorems.hex_5a.hex_df.Thm_GlobalTheory_Reg_ChartGenerator_generates_stalk
-- name    : GlobalTheory.Reg.ChartGenerator.generates_stalk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:09:02.832012+00:00
-- url     : https://prove2.me/theorems/5adf142d-aca7-4032-a679-b82499508384
-- title:
--   Chart Generator: generates stalk
-- statement:
--   The Chart Generator construction uses the generates stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsChartGeneratorPullbackGeneratesFibre.lean#L96-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsChartGeneratorPullbackGeneratesFibre.lean#L96-L166

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_55.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFibreSectionNowhereZeroOfPullbackTriple
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSecPullNonzeroOnFibres
import Definitions.hex_1d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartGeneratorPullbackGeneratesFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.ChartGenerator
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 GlobalTheory.SectionBaseChange GlobalTheory.SecTransport GlobalTheory.Frames

theorem GlobalTheory.Reg.ChartGenerator.generates_stalk (hT : SecTwistSt) {S : Scheme.{0}} (P : PolAV S) {B : Scheme.{0}}
    {t : B ⟶ S} {X' : Scheme.{0}} {q : X' ⟶ B} {φ : X' ⟶ P.A.left} (hφ : IsPullback φ q P.A.hom t) {L' : LB X'}
    (hL' : L'.IsLB) (hw : LBIso L' (P.L.pull φ)) (θ : L'.Sec) (hθ : ∀ y : B, ∃ x : X', q x = y ∧ x ∈ nonzeroLocus θ)
    (s : L'.Sec) (p : B) :
    (∃ (U : B.Opens) (a : Γ(B, U)), p ∈ U ∧ ∀ k, ∀ x ∈ L'.U k, q x = p →
      gs (𝟙 X') x _ (s.f k) = gs q x U a * gs (𝟙 X') x _ (θ.f k)) ∧
    ∀ (U : B.Opens) (a a' : Γ(B, U)), p ∈ U →
      (∀ k, ∀ x ∈ L'.U k, q x ∈ U → gs (𝟙 X') x _ (s.f k) = gs q x U a * gs (𝟙 X') x _ (θ.f k)) →
      (∀ k, ∀ x ∈ L'.U k, q x ∈ U → gs (𝟙 X') x _ (s.f k) = gs q x U a' * gs (𝟙 X') x _ (θ.f k)) →
      gs (𝟙 B) p U a = gs (𝟙 B) p U a' := by sorry
