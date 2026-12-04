-- Prove2me | Theorems.hex_bb.hex_e2.Thm_GlobalTheory_ColApprox_subst_univ
-- name    : GlobalTheory.ColApprox.subst_univ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:07:31.407685+00:00
-- url     : https://prove2.me/theorems/bbe2f42c-90c5-594e-9e04-4eabef66137f
-- title:
--   Col Approx: subst univ
-- statement:
--   The Col Approx construction uses the subst univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L310-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L310-L327

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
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

theorem GlobalTheory.ColApprox.subst_univ (L : LogFGL v d) {hL : PS C 1 d} {h : PS C 2 d} (cL : constantCoeff hL = 0)
    (ch : constantCoeff h = 0) (k : ℕ) {n : ℕ} (g : PS C n d) (c : Fin n ⊕ Fin m ⊕ Fin m × Fin m → Λ → C) :
    subst (fun s : (Fin n ⊕ Fin m ⊕ Fin m × Fin m) × Fin d =>
        ∑ l, (c s.1 l * u l s.2) • (X l : MvPowerSeries Λ C))
      (germ (τ := (Fin n ⊕ Fin m ⊕ Fin m × Fin m) × Fin d) hL h k g
        (fun j => exPt L fun e => X (Sum.inl j, e)) (fun b => exPt L fun e => X (Sum.inr (Sum.inl b), e))
        fun b b' => exPt L fun e => X (Sum.inr (Sum.inr (b, b')), e)) =
      germ hL h k g (fun j => exPt L (lin u (c (Sum.inl j)))) (fun b => exPt L (lin u (c (Sum.inr (Sum.inl b)))))
        fun b b' => exPt L (lin u (c (Sum.inr (Sum.inr (b, b'))))) := by sorry
