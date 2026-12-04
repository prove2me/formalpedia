-- Prove2me | Theorems.hex_bb.hex_6a.Thm_GlobalTheory_ColApprox_exists_germ_close
-- name    : GlobalTheory.ColApprox.exists_germ_close
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:02:34.837537+00:00
-- url     : https://prove2.me/theorems/bb6a5fc1-c237-588e-9f58-bb5a02fe7ea6
-- title:
--   Col Approx: exists germ close
-- statement:
--   The Col Approx construction uses the exists germ close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L331-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L331-L428

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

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

theorem GlobalTheory.ColApprox.exists_germ_close (hR : ∀ r, IsIntV v (algebraMap R C r)) {h : PS C 2 d} (hc : B.IsCanonGauge C h) (w0 : O)
    (hu : ∀ l e, IsIntV v (u l e)) (hσ : ∀ b a, IsIntV v (σ b a)) {n : ℕ}
    (hU : ∀ x : Fin m → Fin n → O, ∃ U : PS R m d, FB.toK C U = FB.expS C ((∑ j : Fin n, ev (n := m)
      ![colSum B (fun b => x b j) (List.finRange m)] (B.hL C h w0)) - ∑ b : Fin m, ∑ b' : Fin m, ev (n := m)
        ![pt C d b, comp1 (B.actK C (w0 * ∑ j : Fin n, star (x b j) * x b' j)) (pt C d b')] h))
    (P : MvPolynomial Λ C) (k : ℕ) (g : PS C n d) (hg : MvIsInt v g) :
    ∃ K : ℝ, ∀ (M : ℝ) (x : Fin m → Fin n → O) (β : Fin m → Fin n → C), (∀ b j, IsIntV v (β b j)) →
      (∀ b j, ((M : ℝ) : WithTop ℝ) ≤ v (β b j - σ b (x b j))) →
      (∀ b b', ((M : ℝ) : WithTop ℝ) ≤ v (σ b' (w0 * ∑ j : Fin n, star (x b j) * x b' j))) →
      ∃ f : PS C m d, MvIsInt v f ∧ ((M - K : ℝ) : WithTop ℝ) ≤
        v (derivAt0 P (subst (fun q : Fin n × Fin d => exPt (logFGLOf v G hG) (lin u fun l => β (col l) q.1) q.2)
            (g * FB.expS C ((k : C) • ∑ j : Fin n, ev (n := n) ![pt C d j] (B.hL C h w0)))) -
          derivAt0 P (subst (colExp col u (logFGLOf v G hG)) f)) := by sorry
