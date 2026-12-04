-- Prove2me | Theorems.hex_83.hex_b6.Thm_DeltaFormSums_GlobalTheory_CompanionTheory_InfAssembly_opNorm_bound
-- name    : DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly.opNorm_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:39:08.64248+00:00
-- url     : https://prove2.me/theorems/83b62ef4-5124-52e1-b0c1-5b6d2457131b
-- title:
--   Inf Assembly: op Norm bound
-- statement:
--   The Inf Assembly construction uses the op Norm bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSumSizeBoundLargeDataFromFactors.lean#L683-L737
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSumSizeBoundLargeDataFromFactors.lean#L683-L737

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_16.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryConjSplitSupportedFiniteAdelicPoi
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_20.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorBoundAtEmbeddingOfComplexOpNormSq
import Definitions.hex_84.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSumSizeBoundLargeDataFromFactors
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DeltaFormSums
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
noncomputable section
open DeltaFormSums.GlobalTheory DeltaFormSums.GlobalTheory.CompanionTheory DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.UG
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (ch : Choice R)

theorem DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly.opNorm_bound {F : Face D A} (C sb : ℝ) (hm : 0 < D.R.m) (hA : 0 ≤ D.R.m * aOne ch.G C sb) (p : InfinitePlace D.what₂.LL)
    {g g' : InfinitePlace D.what₂.LL → ℝ}
    (hOK : ∀ a, ch.S.SumOK A.μ0 (ch.Phi a)) (hD : DepthAt ch) (hS : InfScalAt ch C sb) (hT : InfTensAt ch C) (hN : InfCountAt ch C sb)
    (hC : InfClassAt ch C sb)
    (hg : ∀ (p : InfinitePlace D.what₂.LL) Φ β d, Occurs ch.S.toGridChoice A.μ0 Φ β d → ∀ (c : ch.S.Classes A.μ0 Φ β) (j : Fin D.R.m) B v,
      NrmLe _ p.embedding v B →
        NrmLe _ p.embedding (ch.S.Z.kkMap 1 (d.1 j) (ch.S.ptTop c j) (ch.S.ptTop c (j + 1)) v) (Real.exp (g p) * B))
    (hg' : ∀ (p : InfinitePlace D.what₂.LL) Φ β d, Occurs ch.S.toGridChoice A.μ0 Φ β d → ∀ (c : ch.S.Classes A.μ0 Φ β) (i : Fin D.R.m) B v,
      NrmLe _ p.embedding v B →
        NrmLe _ p.embedding (ch.S.Z.kkMap 1 (d.2 i) (ch.S.ptRow c i) (ch.S.ptRow c (i + 1)) v) (Real.exp (g' p) * B))
    (hP : InfPairAt ch C sb) (hPsi : InfPsiAt ch) (hForm : InfFormAt F ch C sb)
    {X' : InfinitePlace D.what₂.LL → Matrix (Fin ch.n) (Fin ch.n) ℂ} {M : Submodule (𝓞 D.what₂.LL) (Fin ch.n → D.what₂.LL)}
    (hTL : IsTestLat ch.G ch.rp ch.n ch.e X' M)
    {X : InfinitePlace D.what₂.LL → Matrix (Fin ((A.fam.R A.μ0).nV (A.fam.lvl F.P0 F.ψ0))) (Fin ((A.fam.R A.μ0).nV (A.fam.lvl F.P0 F.ψ0))) ℂ}
    (hX : IsMetric ((A.fam.R A.μ0).HV (A.fam.lvl F.P0 F.ψ0)) X)
    {V : Matrix (Fin ch.n) (Fin ((A.fam.R A.μ0).nV (A.fam.lvl F.P0 F.ψ0))) D.what₂.LL}
    (hV : ∀ x a, D.what₂.embLL (V.mulVec x a) = vK ch A.μ0 (formOf F A.μ0 x) a) :
    Formalism.HN.opNormAt (Pi.basisFun _ _) X (Pi.basisFun _ _) X' p V.mulVecLin ^ 2 ≤
      Real.exp (D.R.m * aOne ch.G C sb) ^ 11 * Real.exp (C * (D.R.m : ℝ) ^ 2 * (bigN D : ℝ) ^ 2 * sig ch.G) ^ 2 * Real.exp (aOne ch.G C sb) *
        Real.exp (D.R.m * g p) * Real.exp (D.R.m * g' p) := by sorry
