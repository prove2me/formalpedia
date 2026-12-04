-- Prove2me | Theorems.hex_99.hex_fe.Thm_Formalism_L2_DIV_linkDIV_L2R3_def
-- name    : Formalism.L2.DIV.linkDIV_L2R3_def
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:08:39.724925+00:00
-- url     : https://prove2.me/theorems/99fe92b9-a769-5ac1-9b2b-f843de56e454
-- title:
--   DIV: link DIV L2 R3 def
-- statement:
--   The DIV construction uses the link DIV L2 R3 def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TwistedPlaceEtaSumLeExtended.lean#L329-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TwistedPlaceEtaSumLeExtended.lean#L329-L367

import Mathlib
import Definitions.hex_1f.hex_a1.Def_Formalism_LocalToGlobal_Divisibility_LinkDefN
import Definitions.hex_89.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Definitions.hex_d1.hex_90.Def_Formalism_LocalToGlobal_Divisibility_TwistedPlaceEtaSumLeExtended
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_aa.hex_f6.Thm_Formalism_L2_DIV_DivisionPackage_val2
import Theorems.hex_e4.hex_18.Thm_Formalism_L2_G_ServJoint_VGeq_vw
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_8e.hex_21.Thm_Formalism_NG_QuotientPowerLengths_core
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_23.hex_1a.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_core
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
open Formalism.BasicNotions Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {Rk : Ranks} {W : Wts X Pr.Word Rk} {Ch : Chars X Pr Rk.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {Sg : Set ℕ}
  {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}

theorem Formalism.L2.DIV.linkDIV_L2R3_def [IsTotallyComplex X.K] (A3 : FamIn3 X.K G Pl0 I0 Ty T m) {s : ℕ} (hOk : A3.fam3.Ok3 s)
    (hsep : A3.fam3.TypesSep3) (P0 : Subgroup G) (ψ0 : P0 →* X.Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* X.Kˣ) (hX : X.Ok)
    {P : LevFam X.E X.K Rk.r Pr.vGs} (Xg : Finset (Formalism.L2.Col.G0 X.E Pr.vGs Rk.r → X.K)) {m2 : ℕ} {Gc : ChGlob X Rk.m}
    (mu : A3.fam3.base3.Tup → Tup X.F X.E X.K Sg) (cst : ∀ t, LocCst X (rowSG Pr sel (mu t)))
    (L : ∀ t, ChIdx X Pr Rk (QE sel (mu t : Chr X.F X.E X.K))) (hL : ∀ t, (L t).Ok Ch sel (mu t) (cst t) Gc m2)
    (hP : ∀ t, (mtildeGSD W Ch sel (mu t) P).Ok) (Mem : Type) (wd : Mem → Pr.Word) (b : ∀ t, Mem → (L t).β (m2 + 1))
    (hY : ∀ t x, YbHyp (R := Rk) sel (mu t) (cst t) (L t) (wd x) m2 (b t x))
    (Am : Formalism.L2.Ker.Amb X) (hK : ∀ t x, Formalism.L2.Ker.KerEquivC W Ch sel (mu t) (cst t) (L t) Am (wd x) m2 (b t x) (hY t x) P)
    (hF : ∀ t x j, (chF W sel (mu t) (L t) (wd x) j).Ok) (hE : ∀ x, (evGSD W Ch sel (mu A3.fam3.base3.μ0) P (wd x)).Ok)
    (ev : ∀ (Zs : DefSub A3.fam3.amb3) t, (Fin ((A3.side3 P1 ψ1 Zs).nV t) → X.K) →ₗ[X.K] V0X W Ch sel (mu t) Xg P)
    (Sp : ∀ Zs : DefSub A3.fam3.amb3,
      SPer (colFace hX (A3.side3 P1 ψ1 Zs) Xg mu cst L hL hP Mem wd b hY (kerRec mu cst L wd b hY Am hK) hF (ev Zs)))
    (Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3) (cf : ConvFace A3.fam3.base3) (C CH : ℝ)
    (Pk : IndefPkgR A3.fam3.amb3
      (Formalism.IndefR.Cx.faceOf3 A3 P0 ψ0 P1 ψ1
        (fun Zs => colFace hX (A3.side3 P1 ψ1 Zs) Xg mu cst L hL hP Mem wd b hY (kerRec mu cst L wd b hY Am hK) hF (ev Zs)) Sp Zsc)
      cf C CH)
    {Pl : Type} [Fintype Pl] [DecidableEq Pl] (R : RecNums A3.fam3.base3.J Pl) (x : Mem)
    (Nu : Submodule (𝓞 X.K) (Fin (ramDim W Ch hX (wd x)) → X.K)) (sg : HeightOneSpectrum (𝓞 X.K) → ℝ)
    (I : DivInputsDef3 A3 s P0 ψ0 P1 ψ1 (fun Zs => colFace hX (A3.side3 P1 ψ1 Zs) Xg mu cst L hL hP Mem wd b hY (kerRec mu cst L wd b hY Am hK) hF (ev Zs)) Sp Zsc cf C CH Pk R x Nu sg)
    (val2 : ∀ w, ∀ φ ∈ Nu, ∀ F ∈ (A3.side3 P1 ψ1 Pk.Zs).Mt (Pk.core.cols.μ w),
      (colFace hX (A3.side3 P1 ψ1 Pk.Zs) Xg mu cst L hL hP Mem wd b hY (kerRec mu cst L wd b hY Am hK) hF (ev Pk.Zs)).Pt x
          (Pk.core.cols.μ w) φ F = 0 ∨
        sg w ≤ (vw w ((colFace hX (A3.side3 P1 ψ1 Pk.Zs) Xg mu cst L hL hP Mem wd b hY (kerRec mu cst L wd b hY Am hK) hF
          (ev Pk.Zs)).Pt x (Pk.core.cols.μ w) φ F) : ℝ))
    (hQ : ChainTie I.ch (memQ (A := kerRec mu cst L wd b hY Am hK) (hF := hF) hE (x := x))) (h0 : FirstCols hE hQ) :
    DivClausesR Pk.core R x Nu sg ∧
      (∀ y : Fin (I.ch.c 0) → X.K,
        hQ.coL ((chainMat I.ch.Kj ⟨(memQ (A := kerRec mu cst L wd b hY Am hK) (hF := hF) hE (x := x)).n + 1, by have := hQ.hmm; omega⟩).mulVec y) =
          Formalism.L2.Ker.colMu W Ch sel (mu A3.fam3.base3.μ0) (cst A3.fam3.base3.μ0) (L A3.fam3.base3.μ0) Am (wd x) m2 (b A3.fam3.base3.μ0 x)
            (hY A3.fam3.base3.μ0 x) P (hK A3.fam3.base3.μ0 x) (hF A3.fam3.base3.μ0 x) (hL A3.fam3.base3.μ0)
            (colOfCoord W Ch hX (wd x) fun i => y (Fin.cast I.ch.c0.symm i))) ∧
      ∀ (φ : Fin (ramDim W Ch hX (wd x)) → X.K) (F : Fin ((A3.side3 P1 ψ1 Pk.Zs).nV A3.fam3.base3.μ0) → X.K),
        I.ch.PtL ((chainMat I.ch.Kj (Fin.last I.ch.mm)).mulVec fun i => φ (Fin.cast I.ch.c0 i)) F =
          colPerL (hP A3.fam3.base3.μ0) Xg (wd x) (ev Pk.Zs A3.fam3.base3.μ0)
            (Formalism.L2.Ker.colMu W Ch sel (mu A3.fam3.base3.μ0) (cst A3.fam3.base3.μ0) (L A3.fam3.base3.μ0) Am (wd x) m2 (b A3.fam3.base3.μ0 x)
              (hY A3.fam3.base3.μ0 x) P (hK A3.fam3.base3.μ0 x) (hF A3.fam3.base3.μ0 x) (hL A3.fam3.base3.μ0) (colOfCoord W Ch hX (wd x) φ)) F := by sorry
