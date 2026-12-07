-- Prove2me | Theorems.hex_4b.hex_03.Thm_GlobalTheory_DblKInfFin_vacSp_fin
-- name    : GlobalTheory.DblKInfFin.vacSp_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:20:56.386496+00:00
-- url     : https://prove2.me/theorems/4b036a8a-3624-5266-a365-b71b1d919262
-- title:
--   Dbl KInf Fin: vac Sp fin
-- statement:
--   The Dbl KInf Fin construction uses the vac Sp fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairUnfoldingOrbit.lean#L61-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairUnfoldingOrbit.lean#L61-L99

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_59.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsDIffDOp
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_75.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockSpaceStableArchimedeanMaximalCompa
import Definitions.hex_59.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuaSpanFiniteDimensionalDualPair
import Definitions.hex_fd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalArchimedeanSchwartzFockOperator
import Definitions.hex_ce.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingOrbit
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblKInfFin
open GlobalTheory.ThK.EvAt0.PolD Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.KInfPol
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.DblKInfFin.vacSp_fin (B : Base F E) (hb : B.IsGood σ) (M : Model σ X W) {r s r' s' : ℕ}
    (A : InfinitePlace F → Matrix (Fin n) (Ix r s) ℂ) (C : InfinitePlace F → Matrix (Fin d) (Ix r' s') ℂ)
    (hA : ∀ w, IsFrame (X.J.map (B.emb w).1) (A w)) (hAθ : ∀ w, X.θ w * A w = A w * Jm r s)
    (hC : ∀ w, IsFrame (Complex.I • W.J.map (B.emb w).1) (C w)) (hCθ : ∀ w, W.θ w * C w = C w * Jm r' s') :
    FiniteDimensional ℂ (GlobalTheory.FockKFin.vacSp M B.emb) := by sorry
