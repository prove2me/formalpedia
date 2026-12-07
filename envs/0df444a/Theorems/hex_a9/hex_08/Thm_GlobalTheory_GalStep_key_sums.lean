-- Prove2me | Theorems.hex_a9.hex_08.Thm_GlobalTheory_GalStep_key_sums
-- name    : GlobalTheory.GalStep.key_sums
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:28:50.888488+00:00
-- url     : https://prove2.me/theorems/a9087def-f7c9-5120-afa8-b8fff6fa0c74
-- title:
--   Gal Step: key sums
-- statement:
--   The Gal Step construction uses the key sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyImageMemBdRplusLattice.lean#L35-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyImageMemBdRplusLattice.lean#L35-L61

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_1b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensor
import Definitions.hex_19.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EPowXiExtMemMan
import Definitions.hex_05.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedDifferenceIdealPowerMemStatement
import Definitions.hex_f7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElementMovingTiltedUniformizerStatement
import Definitions.hex_13.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerEpsPowSubOneEqEisensteinMulUnitStatement
import Definitions.hex_ad.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisEisensteinEvalEqMulUnitCoeffDeRhamPlusStatement
import Definitions.hex_f8.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinEvalNonZeroDivisorNatCastIsUnitStatement
import Definitions.hex_c3.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinGaloisScalesDeRhamPeriodsByUnitPow
import Definitions.hex_b7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorFormulaPiInvPrimeModEisensteinPowStatement
import Definitions.hex_12.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyImageMemBdRplusLattice
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.GalStep

theorem GlobalTheory.GalStep.key_sums (hF : GlobalTheory.Published.FontaineBcris) (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a] (hl2 : l ≠ 2) (ι : Type) [Fintype ι] [DecidableEq ι] (P : PhiMod ↥(OL LL) ↥LL.1 l e a ι) (T : QLat LL) (I : Ident (thetaW a LL) ϖ P T) (jB : (ι → OB l ↥(OL LL)) ≃ₗ[OB l ↥(OL LL)] TW (OB l ↥(OL LL)) T) (Pl : LocPrime l) (AI : LocAinf l Pl) (hStd : IsStd Pl AI) (hCmp : IsCrisCmp I jB) (hHor : IsHoriz (thetaW a LL) ϖ (sQ l) P jB) (jD : (ι → OD l ↥(OL LL)) ≃ₗ[OD l ↥(OL LL)] TW (OD l ↥(OL LL)) T) (hjD : ∀ (c : ι → OA l ↥(OL LL)) (z : TW (OA l ↥(OL LL)) T), I.j (inclV l ↥(OL LL) ι c) = TWincl (inclO l ↥(OL LL)) T z → jD (fun i => toOD l ↥(OL LL) (c i)) = TWincl (toOD l ↥(OL LL)) T z)
    (α b : ℕ) (hα : ∀ v ∈ P.L, E ↥LL.1 l e ^ α • v ∈ P.M) (g : Gl l) (hg : sQ l g ∈ GK (ϖ.field a)) (ε : OCb l) (c : ℕ)
    (hk : ∀ k : ℕ, ϖ.kummer (sQ l (g ^ k)) = ε ^ (c * k)) {m : Vec ↥LL.1 a ι} (hm : m ∈ P.M)
    {wx : Vec ↥LL.1 a ι} (hwx : wx ∈ P.Mext (invL l (S ↥(OL LL) ↥LL.1 e))) (hwxdef : P.xiExt wx = E ↥LL.1 l e ^ b • m) (j : ι)
    (k : ℕ) : ∑ i ∈ Finset.range (α + b), ((toOD l ↥(OL LL) (1 ⊗ₜ WittVector.teichmuller l ε) ^ c) ^ k - 1) ^ i *
      Ring.inverse (i.factorial : OD l ↥(OL LL)) *
      YD (thetaW a LL) ϖ (E ↥LL.1 l e ^ α • P.xiExt (fun τ k => descN ↥LL.1 i (wx τ k))) j ∈
      Ideal.span {ED ↥LL.1 (thetaW a LL) ϖ ^ (α + b)} := by sorry
