-- Prove2me | Theorems.hex_80.hex_2a.Thm_Formalism_L2_DIV_division_height_bound_statement
-- name    : Formalism.L2.DIV.division_height_bound_statement
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:57:48.274483+00:00
-- url     : https://prove2.me/theorems/802abfd2-a2e7-59dd-b05a-a0bc7acc0d2a
-- title:
--   DIV: division height bound statement
-- statement:
--   The DIV construction uses the division height bound statement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean#L991-L1026
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean#L991-L1026

import Mathlib
import Definitions.hex_bc.hex_82.Def_Formalism_LocalToGlobal_Divisibility_Inputs
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_b3.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteForms_QuadraticExampleRankThreePackage
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_72.hex_d7.Def_Formalism_DivisorInequality_BaseLevelBoundsWithCovolume
import Definitions.hex_9c.hex_95.Def_Formalism_DivisorInequality_DivisorInequalityProofs_EvenDegreeWeightBounds
import Definitions.hex_92.hex_13.Def_Formalism_BranchSandwichDivisors_ChainDenominatorCoupled
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_af.hex_8b.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_PerEmbeddingCoupledBound
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.LatticeIndexTer (ph)
open Formalism.BasicNotions Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {Rk : Ranks} {W : Wts X Pr.Word Rk} {Ch : Chars X Pr Rk.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {Sg : Set ℕ}
  {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
open Formalism.MainNotions

theorem Formalism.L2.DIV.division_height_bound_statement [IsTotallyComplex X.K] (A : FamIn X.K G Pl0 T m) {s : ℕ} (hOk : A.fam.Ok s) (hsep : A.fam.TypesSep)
    (P0 : Subgroup G) (ψ0 : P0 →* X.Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* X.Kˣ) (hX : X.Ok)
    {P : LevFam X.E X.K Rk.r Pr.vGs} (Xg : Finset (G0 X.E Pr.vGs Rk.r → X.K)) {m2 : ℕ} {Gc : ChGlob X Rk.m}
    (mu : A.fam.base.Tup → Tup X.F X.E X.K Sg) (cst : ∀ t, LocCst X (rowSG Pr sel (mu t)))
    (L : ∀ t, ChIdx X Pr Rk (QE sel (mu t : Chr X.F X.E X.K))) (hL : ∀ t, (L t).Ok Ch sel (mu t) (cst t) Gc m2)
    (hP : ∀ t, (mtildeGSD W Ch sel (mu t) P).Ok) (Mem : Type) (wd : Mem → Pr.Word) (b : ∀ t, Mem → (L t).β (m2 + 1))
    (hY : ∀ t x, YbHyp (R := Rk) sel (mu t) (cst t) (L t) (wd x) m2 (b t x))
    {D : D7} (sm : Formalism.L2.Ker.Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Formalism.L2.Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ)
    (cD : D.what₂.Tau → ℂ)
    (hK : ∀ t x, Formalism.L2.Ker.KerEquivC W Ch sel (mu t) (cst t) (L t) (Formalism.L2.Ker.ambOf sm B χ cD) (wd x) m2 (b t x) (hY t x) P)
    (hF : ∀ t x j, (chF W sel (mu t) (L t) (wd x) j).Ok) (hE : ∀ x, (evGSD W Ch sel (mu A.fam.base.μ0) P (wd x)).Ok)
    (ev : ∀ (Zs : DefSub A.fam.amb) t, (Fin ((A.side P1 ψ1 Zs).nV t) → X.K) →ₗ[X.K] V0X W Ch sel (mu t) Xg P)
    (Sp : ∀ Zs : DefSub A.fam.amb, SPer (colFace hX (A.side P1 ψ1 Zs) Xg mu cst L hL hP Mem wd b hY
      (kerRec mu cst L wd b hY (Formalism.L2.Ker.ambOf sm B χ cD) hK) hF (ev Zs)))
    (Zsc : DefSub A.fam.amb → IndefScale A.fam.base) (C CH : ℝ)
    (Pk : IndefPkg A.fam.amb
      (faceOf A P0 ψ0 P1 ψ1 (fun Zs => colFace hX (A.side P1 ψ1 Zs) Xg mu cst L hL hP Mem wd b hY
        (kerRec mu cst L wd b hY (Formalism.L2.Ker.ambOf sm B χ cD) hK) hF (ev Zs)) Sp Zsc) C CH)
    {Pl : Type} [Fintype Pl] [DecidableEq Pl] (R : RecNums A.fam.base.J Pl) (x : Mem)
    (Nu : Submodule (𝓞 X.K) (Fin (ramDim W Ch hX (wd x)) → X.K)) (sg : HeightOneSpectrum (𝓞 X.K) → ℝ)
    (I : DivInputs Pk.core R x Nu sg)
    (hQ : ChainTie I.ch (memQ (A := kerRec mu cst L wd b hY (Formalism.L2.Ker.ambOf sm B χ cD) hK) (hF := hF) hE (x := x)))
    (h0 : FirstCols hE hQ) :
    DivClauses Pk.core R x Nu sg ∧
      (∀ y : Fin (I.ch.c 0) → X.K,
        hQ.coL ((chainMat I.ch.Kj ⟨(memQ (A := kerRec mu cst L wd b hY (Formalism.L2.Ker.ambOf sm B χ cD) hK) (hF := hF) hE (x := x)).n + 1,
            by have := hQ.hmm; omega⟩).mulVec y) =
          Formalism.L2.Ker.colMu W Ch sel (mu A.fam.base.μ0) (cst A.fam.base.μ0) (L A.fam.base.μ0) (Formalism.L2.Ker.ambOf sm B χ cD) (wd x) m2
            (b A.fam.base.μ0 x) (hY A.fam.base.μ0 x) P (hK A.fam.base.μ0 x) (hF A.fam.base.μ0 x) (hL A.fam.base.μ0)
            (colOfCoord W Ch hX (wd x) fun i => y (Fin.cast I.ch.c0.symm i))) ∧
      ∀ (φ : Fin (ramDim W Ch hX (wd x)) → X.K) (F : Fin ((A.side P1 ψ1 Pk.Zs).nV A.fam.base.μ0) → X.K),
        I.ch.PtL ((chainMat I.ch.Kj (Fin.last I.ch.mm)).mulVec fun i => φ (Fin.cast I.ch.c0 i)) F =
          colPerL (hP A.fam.base.μ0) Xg (wd x) (ev Pk.Zs A.fam.base.μ0)
            (Formalism.L2.Ker.colMu W Ch sel (mu A.fam.base.μ0) (cst A.fam.base.μ0) (L A.fam.base.μ0) (Formalism.L2.Ker.ambOf sm B χ cD) (wd x) m2
              (b A.fam.base.μ0 x) (hY A.fam.base.μ0 x) P (hK A.fam.base.μ0 x) (hF A.fam.base.μ0 x) (hL A.fam.base.μ0) (colOfCoord W Ch hX (wd x) φ)) F := by sorry
