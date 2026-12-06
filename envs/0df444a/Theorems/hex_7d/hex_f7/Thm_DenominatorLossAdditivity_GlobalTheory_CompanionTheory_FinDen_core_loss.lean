-- Prove2me | Theorems.hex_7d.hex_f7.Thm_DenominatorLossAdditivity_GlobalTheory_CompanionTheory_FinDen_core_loss
-- name    : DenominatorLossAdditivity.GlobalTheory.CompanionTheory.FinDen.core_loss
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:09:58.348601+00:00
-- url     : https://prove2.me/theorems/7df79a1e-74fc-555d-b1f7-20621b6678ab
-- title:
--   Fin Den: core loss
-- statement:
--   The Fin Den construction uses the core loss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSumDenominatorBoundOfFactorClaims.lean#L280-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSumDenominatorBoundOfFactorClaims.lean#L280-L338

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_66.hex_6a.Def_Formalism_PairingDivisors_PairingDivisorProofs_ValAdd
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_c6.hex_fe.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormEqOneOfNotMem
import Definitions.hex_10.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_TwistedLatticeNaturality
import Definitions.hex_cc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthogonalSumCoefficientLatticeIsLatticeAndDual
import Definitions.hex_92.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinClAndGamOrd
import Definitions.hex_16.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryConjSplitSupportedFiniteAdelicPoi
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Definitions.hex_33.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSumDenominatorBoundOfFactorClaims
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DenominatorLossAdditivity
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
open DenominatorLossAdditivity.GlobalTheory DenominatorLossAdditivity.GlobalTheory.CompanionTheory DenominatorLossAdditivity.GlobalTheory.CompanionTheory.FinDen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
set_option maxHeartbeats 1600000
open Classical

theorem DenominatorLossAdditivity.GlobalTheory.CompanionTheory.FinDen.core_loss (ch : Choice R) {t : T} {w : PlL D} {Φ : ch.G.Datum} (hS : ch.S.SumOK t Φ)
    (hD : ∀ β ∈ ch.S.supp t Φ, ∃ τ, IsCosetExpansion ch.S.toGridChoice t Φ β (expDepth ch.S.toGridChoice t Φ β) τ)
    {aC aD aG aT aR aP aF : ℝ}
    (hC : ∀ β ∈ ch.S.supp t Φ, LossLe w (∏ v, ((ch.S.term t Φ β v).coef : ℂ)) aC)
    (hDat : ∀ β ∈ ch.S.supp t Φ, ∀ x y, LossLe w (∏ v, (ch.S.term t Φ β v).datum (ch.S.colAt t v x) (ch.S.rowAt t v y)) aD)
    (hG : ∀ β (c : ch.S.Classes t Φ β), LossLe w (ch.S.invGam c) aG)
    (hT : ∀ β d, Occurs ch.S.toGridChoice t Φ β d → ∀ (c : ch.S.Classes t Φ β) (j : Fin D.R.m) (a : ℝ) v,
      InLat _ w a (latAt ch.S.toGridChoice (.top j) (ch.S.ptTop c j)) v →
      InLat _ w (a + aT) (latAt ch.S.toGridChoice (.top (j + 1)) (ch.S.ptTop c (j + 1)))
        (ch.S.Z.kkMap 1 (d.1 j) (ch.S.ptTop c j) (ch.S.ptTop c (j + 1)) v))
    (hR : ∀ β d, Occurs ch.S.toGridChoice t Φ β d → ∀ (c : ch.S.Classes t Φ β) (i : Fin D.R.m) (a : ℝ) v,
      InLat _ w a (latAt ch.S.toGridChoice (.grid i D.R.m) (ch.S.ptRow c i)) v →
      InLat _ w (a + aR) (latAt ch.S.toGridChoice (.grid (i + 1) D.R.m) (ch.S.ptRow c (i + 1)))
        (ch.S.Z.kkMap 1 (d.2 i) (ch.S.ptRow c i) (ch.S.ptRow c (i + 1)) v))
    (hP : ∀ (y : FinPt ch.G (.grid D.R.m D.R.m)) (a a' : ℝ) u v,
      InLat _ w a (latAt ch.S.toGridChoice (.top D.R.m) (finEmb ch.G.sp.topDec y)) u →
      InLat _ w a' (latAt ch.S.toGridChoice (.grid D.R.m D.R.m) y) v → LossLe w (lastPair ch.G u v) (a + a' + aP))
    (Ψ : FinPt ch.G (.top 0) → VV ℂ (wt ch.G (.top 0)))
    (hΨ : ∀ x, InLat _ w 0 (latAt ch.S.toGridChoice (.top 0) x) (rhoVr (tauE D) _ (ch.S.N.fr (.top 0))⁻¹ (Ψ x)))
    (Fm : FinPt ch.G (.grid 0 D.R.m) → VV ℂ (listedWt ch.G (.grid 0 D.R.m)))
    (hF : ∀ y, InLat _ w aF (latAt ch.S.toGridChoice (.grid 0 D.R.m) y) (rowVal ch.S.toGridChoice (Fm y))) :
    LossLe w (ch.S.vCore t Φ Ψ Fm) (aC + (aG + (aD + (0 + D.R.m * aT + (aF + D.R.m * aR) + aP)))) := by sorry
