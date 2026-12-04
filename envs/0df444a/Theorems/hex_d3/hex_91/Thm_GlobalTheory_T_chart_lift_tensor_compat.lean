-- Prove2me | Theorems.hex_d3.hex_91.Thm_GlobalTheory_T_chart_lift_tensor_compat
-- name    : GlobalTheory.T.chart_lift_tensor_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:38.324119+00:00
-- url     : https://prove2.me/theorems/d391ddd9-c770-5bab-954d-148570b471ab
-- title:
--   T: chart lift tensor compat
-- statement:
--   The T construction uses the chart lift tensor compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartLiftTensorCompatStatement.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartLiftTensorCompatStatement.lean#L8-L17

import Mathlib
import Definitions.hex_ae.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLiftTensorCompat
import Mathlib
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_aa.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLiftTensorCompatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso GlobalTheory.CompanionTheory.DisoHm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chart_lift_tensor_compat : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} (h : OL l O) {W : X.Opens} {d : ℕ} (c : Coord q W d) (m : ℕ)
    (cL : Chart (pdm h m) l q (κm l O m) W d)
    (hcL : ∀ i, ev cL.D cL.inV (c.t i) = Ideal.Quotient.mk _ (cL.t i))
    (cO : Chart (dividedPowersBot O) 0 q (Ideal.Quotient.mk ⊥) W d),
    letI := (strV q W).toAlgebra
    ∀ (e : O ⊗[O] Γ(X, W) ≃+* cO.D.B), (∀ r, e (r ⊗ₜ 1) = cO.D.i r) → (∀ i, e (1 ⊗ₜ c.t i) = cO.t i) →
      (∀ f, ev cO.D cO.inV f = Ideal.Quotient.mk _ (e (1 ⊗ₜ f))) →
      ∀ (hT : Good (l := l) cO.D m) (σ : cL.D ⟶ GObj h cO.D m hT),
        (∀ i, σ.φ (cL.t i) = Ideal.Quotient.mk _ (cO.t i)) → Function.Bijective σ.φ := by sorry
