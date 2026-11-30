-- Prove2me | Theorems.hex_d1.hex_e2.Thm_GlobalTheory_Reg_UnitBall_as_le_liftable
-- name    : GlobalTheory.Reg.UnitBall.as_le_liftable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:56:06.095903+00:00
-- url     : https://prove2.me/theorems/d1e290c4-67f7-5e31-8702-0ce85d84ba83
-- title:
--   Unit Ball: as le liftable
-- statement:
--   The Unit Ball construction uses the as le liftable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/LocStructStRecord.lean#L517-L568
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/LocStructStRecord.lean#L517-L568

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_ec.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EfRankSum
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuationsStatement
import Definitions.hex_86.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IntegralElementsGenericLinearSectionGaussPointStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SubalgebraEqIntegralClosureOfValuesResiduesStatement
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRatioFormsAtPointsStatement
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GaussValuationDensityGenerationLocalisationStatement
import Definitions.hex_5f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosureStatement
import Definitions.hex_e8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralCongrWeakApproximationStatement
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LocStructStRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.UnitBall
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
variable {y : PtsG G la → E.Pt' la} (hs : ∀ ζ, SecPt ζ (y ζ))

theorem GlobalTheory.Reg.UnitBall.as_le_liftable (hfd : FiniteDimensional (Kp (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w)) (hred : IsReduced (OsK (xplus X E hM) la G.w))
    (hU : IsUnif (OsK (xplus X E hM) la G.w) (unifO (xplus X E hM) la G.N)) [∀ ζ : PtsG G la, IsDVRAt ζ]
    {ι : Type} (Ω : ι → Type) [∀ Z, Field (Ω Z)] [∀ Z, Algebra B.KO (Ω Z)] (gF : ∀ Z, X.Forms →ₐ[B.KO] Ω Z)
    (Zc : PtsG G la → ι) (jz : ∀ ζ, Ω (Zc ζ) →+* (hs ζ).T.Fr)
    (htr : ∀ Z, Algebra.trdeg B.KO (Ω Z) = WeightFamilies.dimY D j)
    (h1 : ∀ ζ, ∃ a, vV (hs ζ).T.V (jz ζ a) = 1)
    (h2 : ∀ ζ (u : WeightFamilies.Wt D j) (F : B.Cusp j u), gF (Zc ζ) (X.inc u F) = 0 →
      (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc u F)) = 0)
    (h3 : ∀ ζ (u : WeightFamilies.Wt D j) (F F' : B.Cusp j u),
      jz ζ (gF (Zc ζ) (X.inc u F)) * (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc u F')) =
        jz ζ (gF (Zc ζ) (X.inc u F')) * (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc u F)))
    (h4 : ∀ ζ ζ', ζ ≠ ζ' → Zc ζ = Zc ζ' → ∃ (u : WeightFamilies.Wt D j) (F F' : B.Cusp j u),
      (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc u F')) ≠ 0 ∧ (hs ζ').ev (emb (xplus X E hM) la G.N (X.inc u F')) ≠ 0 ∧
      nval (hs ζ).T.V 1 ((hs ζ).ev (emb (xplus X E hM) la G.N (X.inc u F'))) <
        nval (hs ζ).T.V 1 ((hs ζ).ev (emb (xplus X E hM) la G.N (X.inc u F))) ∧
      nval (hs ζ').T.V 1 ((hs ζ').ev (emb (xplus X E hM) la G.N (X.inc u F'))) <
        nval (hs ζ').T.V 1 ((hs ζ').ev (emb (xplus X E hM) la G.N (X.inc u F)) - (hs ζ').ev (emb (xplus X E hM) la G.N (X.inc u F'))))
    (hB : ∀ Z, CurveLoc.BirAt (xplus X E hM) G.N G.w (gF Z))
    (hC : ∀ Z (u : WeightFamilies.Wt D j) (F : B.Cusp j u), ∃ F' : B.Cusp j u, gF Z (X.inc u F') = gF Z (X.inc u F) ∧
      ∀ Z', Z' ≠ Z → gF Z' (X.inc u F') = 0) :
    As (Op (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w) ≤ liftable hs hU := by sorry
