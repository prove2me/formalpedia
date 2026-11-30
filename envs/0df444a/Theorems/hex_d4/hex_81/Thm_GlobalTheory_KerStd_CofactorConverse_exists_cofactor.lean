-- Prove2me | Theorems.hex_d4.hex_81.Thm_GlobalTheory_KerStd_CofactorConverse_exists_cofactor
-- name    : GlobalTheory.KerStd.CofactorConverse.exists_cofactor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:17:51.158838+00:00
-- url     : https://prove2.me/theorems/d481d65c-d27d-564e-b316-da99d671f047
-- title:
--   Cofactor Converse: exists cofactor
-- statement:
--   The Cofactor Converse construction uses the exists cofactor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralOrbitSeries.lean#L208-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralOrbitSeries.lean#L208-L332

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeries
import Theorems.hex_10.hex_9a.Thm_Formalism_InvariantFactorPaths_G7_mvExp_add
import Theorems.hex_92.hex_df.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual2
import Theorems.hex_2f.hex_7a.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_subst_comb
import Theorems.hex_87.hex_55.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_zXY_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open GlobalTheory GlobalTheory.KerStd
open GlobalTheory.KerStd.CofactorConverse
open Formalism.DworkPowerSeriesWeights (Integral mvExp entLog ZV)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK IsLawOfLog mvExp_add)
open Formalism.L2.Th1.D
open Formalism.L2.Th1.D.Pair
open Formalism.L2.Th1.D.TranslateJetMomentLawAnyIdempotentLevel (pXY zXY_eq dual2 subst_comb)
open MvPowerSeries
variable {K0 K : Type} [NormedField K0] [IsUltrametricDist K0] [CharZero K0] [NormedField K]
  [IsUltrametricDist K] [CharZero K]

theorem GlobalTheory.KerStd.CofactorConverse.exists_cofactor (l d N0 N1 : ℕ) [NeZero d] (σ : K0 →+* K0) (j : K0 →+* K) (hU : UnrOK K0 l σ)
    (hj : ∀ a, ‖j a‖ = ‖a‖) (h2 : 2 ≤ d) (hd : Even d) (F : MvPowerSeries (Fin 2) K0) (hF : IsLawOfLog l F)
    (be0 : MvPowerSeries (Fin 2) K0) (hF1 : F1 F be0) (hF2 : F2 l σ be0)
    (ι : Type) [Fintype ι] [DecidableEq ι] (om oms : ι → K0) (hOw : OwOK d σ om oms)
    (hTr : TrDual d σ om oms) (ζ : K0) (hζ : IsPrimitiveRoot ζ (l ^ d - 1))
    (Φ U : MvPowerSeries (ZV d N0 N1) K) (hUi : Integral U)
    (hΦ : subst (entLog (K := K) (d := d) (N0 := N0) (N1 := N1) l) Φ =
      U * subst (entLog (K := K) (d := d) (N0 := N0) (N1 := N1) l)
        (mvExp (-∑ ab : Fin N0 × Fin N1, subst (fun s : ZMod d =>
          (X (s, ab.1, ab.2) : MvPowerSeries (ZV d N0 N1) K)) (map j (beMean (d := d) l σ be0 om oms ζ))))) :
    ∃ U0 : MvPowerSeries (Bool × ι × Fin N0 × Fin N1) K, Integral U0 ∧
      Φ = thetaInZ (d := d) l j σ om oms (mvExp (-(sumE (map j be0))) * U0) := by sorry
