-- Prove2me | Theorems.hex_b5.hex_ca.Thm_LevelTowerAlt_exists_flagged
-- name    : LevelTowerAlt.exists_flagged
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:59:00.423052+00:00
-- url     : https://prove2.me/theorems/b5caa226-3351-546b-9a57-a5137ac3ee6a
-- title:
--   Level Tower Alt: exists flagged
-- statement:
--   The Level Tower Alt construction uses the exists flagged property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/HodgeCompactCoverPrimes.lean#L32-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/HodgeCompactCoverPrimes.lean#L32-L69

import Mathlib
import Definitions.hex_8d.hex_f1.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_Imports
import Definitions.hex_74.hex_92.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsJoin
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_91.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptGoodReductionDegreeStatement
import Definitions.hex_b7.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptLabelBasesStatement
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBirationalArithVarStatement
import Definitions.hex_16.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSmoothConjInvariantMetricStatement
import Definitions.hex_34.hex_36.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HodgeCompactCoverPrimes
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ}
  {Ω : Type} [Field Ω] [CharZero Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}

theorem LevelTowerAlt.exists_flagged (hW : Out.WeilSt) (A : HodgeCpt Y S y) (x : Sp Ω ⟶ Xo.XF c) (hx : A.ξ ≫ A.f = x ≫ Y.j) (dg : ℕ)
    (hcov : A.IsCover dg) (hS : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∈ S) (hHT : ∀ p ∈ S, HT.HTFree A p) :
    ∃ (Ω' : Type) (_ : Field Ω') (K' : Type) (_ : Fintype K') (J' : K' → Type) (_ : ∀ k, Fintype (J' k))
      (y' : (Σ k, J' k) → Ω') (B : HodgeCpt Y S y') (Fl : B.Flag) (xdeg : CMType H × Fin (D.p + D.q) → K' → ℤ)
      (e : CMType H × Fin (D.p + D.q) → Ω') (i : Ω →+* Ω') (g : B.X ⟶ A.X) (bk : K → K') (bx : ∀ k, J k ≃ J' (bk k)),
      Nonempty K' ∧ Function.Injective bk ∧ (∀ k a, y' ⟨bk k, bx k a⟩ = i (y ⟨k, a⟩)) ∧
      GlobalTheory.CompanionTheory.Ar.Dominates B.ξ A.ξ g i ∧ B.f = g ≫ A.f ∧ B.R = A.R ∧ (∀ p ∈ S, HT.HTFree B p) ∧
      Fl.RootLines xdeg e := by sorry
