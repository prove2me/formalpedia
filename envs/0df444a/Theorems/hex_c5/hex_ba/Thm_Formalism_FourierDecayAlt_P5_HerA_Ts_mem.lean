-- Prove2me | Theorems.hex_c5.hex_ba.Thm_Formalism_FourierDecayAlt_P5_HerA_Ts_mem
-- name    : Formalism.FourierDecayAlt.P5.HerA.Ts_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:41:44.703339+00:00
-- url     : https://prove2.me/theorems/c5ba0aaa-acfd-5ebb-ad9c-629b101ba96e
-- title:
--   Her A: Ts mem
-- statement:
--   The Her A construction uses the Ts mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HerAnalyticFOfCls.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HerAnalyticFOfCls.lean#L19-L28

import Definitions.hex_e8.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairLevStarMul
import Definitions.hex_8f.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMemOfKappa
import Definitions.hex_5c.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairOperatorCommute
import Definitions.hex_ba.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFOfCls
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S]
variable {𝒜 : StarSubalgebra ℂ A}

theorem Formalism.FourierDecayAlt.P5.HerA.Ts_mem (σ : Site A) (hp : σ.p ∈ 𝒜) (hc : σ.c ∈ 𝒜) (hci : σ.ci ∈ 𝒜) (Y : ℂ) (i j : Fin 2) :
    Ts σ Y i j ∈ 𝒜 := by sorry
