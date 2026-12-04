-- Prove2me | Theorems.hex_7c.hex_6b.Thm_GlobalTheory_ColApprox_subst_colSum
-- name    : GlobalTheory.ColApprox.subst_colSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:11:31.869299+00:00
-- url     : https://prove2.me/theorems/7c6bbc7d-ee5c-5eed-ac24-c433ec2d0c4f
-- title:
--   Col Approx: subst col Sum
-- statement:
--   The Col Approx construction uses the subst col Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L287-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L287-L304

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColApprox
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.FGDepth GlobalTheory.FactorDepth GlobalTheory.LawLog
variable {C : Type} [Field C] {d : ℕ} {τ τ' : Type}
variable {Λ : Type} [Fintype Λ]
variable [CharZero C] {v : AddValuation C (WithTop ℝ)} {R : Type} [CommRing R] [Algebra R C] {O : Type} [CommRing O]
  [StarRing O] (B : FB R d O)
variable {G : FGLaw C d} (hGF : G.F = B.FK C) (hG : ∀ a, MvIsInt v (subst (twoVars C d) (G.F a)))
  {m : ℕ} (col : Λ → Fin m) (u : Λ → Fin d → C) (σ : Fin m → O → C)
  (heig : ∀ a l, (dAct C B a).mulVec (u l) = σ (col l) a • u l)
include hGF heig

theorem GlobalTheory.ColApprox.subst_colSum (x : Fin m → O) (s : List (Fin m)) :
    (fun i => subst (colExp col u (logFGLOf v G hG)) (colSum (C := C) B x s i)) =
      exPt (logFGLOf v G hG) (lin u fun l => (s.map fun b => if col l = b then σ b (x b) else 0).sum) := by sorry
