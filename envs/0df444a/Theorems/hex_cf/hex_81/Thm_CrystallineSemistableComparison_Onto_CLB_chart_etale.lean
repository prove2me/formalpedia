-- Prove2me | Theorems.hex_cf.hex_81.Thm_CrystallineSemistableComparison_Onto_CLB_chart_etale
-- name    : CrystallineSemistableComparison.Onto.CLB.chart_etale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:27:02.699712+00:00
-- url     : https://prove2.me/theorems/cf819475-55ea-4cc3-ba04-1188c6799355
-- title:
--   CLB: chart etale
-- statement:
--   The CLB construction uses the chart etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/CLBAlg.lean#L65-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/CLBAlg.lean#L65-L144

import Mathlib
import Definitions.hex_ce.hex_96.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBAlg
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
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.CLB

theorem CrystallineSemistableComparison.Onto.CLB.chart_etale {K A B : Type} [CommRing K] [CommRing A] [CommRing B] {n d : ℕ} (s : K →+* A) (x : Fin n → A)
    (t : Fin d → A) (het : (MvPolynomial.eval₂Hom s (Sum.elim x t) : MvPolynomial (Fin n ⊕ Fin d) K →+* A).Etale)
    (φ : A →+* B) (u : Fin d → B) (k : Fin d) (hs : Function.Surjective (MvPolynomial.eval₂Hom φ u))
    (hr : RingHom.ker (MvPolynomial.eval₂Hom φ u) = Ideal.span (insert (MvPolynomial.X k - 1)
      (Set.range fun j => MvPolynomial.C (t j) - MvPolynomial.C (t k) * MvPolynomial.X j))) :
    (MvPolynomial.eval₂Hom (φ.comp s) (Sum.elim (φ ∘ x) (fun j => if j = k then φ (t k) else u j)) :
      MvPolynomial (Fin n ⊕ Fin d) K →+* B).Etale := by sorry
