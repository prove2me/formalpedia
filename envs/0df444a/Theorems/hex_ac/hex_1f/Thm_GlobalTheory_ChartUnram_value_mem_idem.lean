-- Prove2me | Theorems.hex_ac.hex_1f.Thm_GlobalTheory_ChartUnram_value_mem_idem
-- name    : GlobalTheory.ChartUnram.value_mem_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:18:52.543725+00:00
-- url     : https://prove2.me/theorems/ac1fe6ab-463a-5281-86f1-9215904d6ab2
-- title:
--   Chart Unram: value mem idem
-- statement:
--   The Chart Unram construction uses the value mem idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HarmonicValueIntegralOfUnitDiscriminant.lean#L98-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HarmonicValueIntegralOfUnitDiscriminant.lean#L98-L160

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
import Definitions.hex_eb.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigenLiftsOfDirectionsBiext
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBound
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueBoundOfColumnProducts
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeExists
import Definitions.hex_f0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeIndependenceHarmonic
import Definitions.hex_35.hex_10.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueIntegralOfUnitDiscriminant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.ChartUnram
open ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
variable {R k : Type} [CommRing R] [Field k] [Algebra ℚ k] [Algebra R k]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O]

theorem GlobalTheory.ChartUnram.value_mem_idem (hRQ : TB.IsRQ (R := R) k)
    (B : FB R d O) (h : PS k 2 d) (hg : B.IsCanonGauge k h) (w0 : O) (hw0 : w0 + star w0 = 1) (m : ℕ)
    {T : Type} [Fintype T] (rr : T → ℕ) (cc : T → T) (hcc : ∀ τ, cc (cc τ) = τ) (isX : T → Prop)
    (hX : ∀ τ, isX τ ∨ isX (cc τ)) (hX' : ∀ τ, ¬ (isX τ ∧ isX (cc τ)))
    (σ : T → O →+* k) (hσ : ∀ τ a, σ (cc τ) a = σ τ (star a))
    (hsep : ∀ τ τ', τ ≠ τ' → ∃ a, IsUnit (σ τ a - σ τ' a))
    (hidem : ∀ t : T, ∃ (n : ℕ) (b : Fin n → O) (c : Fin n → R), (∑ i, algebraMap R k (c i) * σ t (b i) = 1) ∧
      ∀ a : O, ∃ m : Fin n → Fin n → ℤ, (∀ i, a * b i = ∑ j, m i j • b j) ∧
        ∀ j, ∑ i, (m i j : k) * algebraMap R k (c i) = σ t a * algebraMap R k (c j))
    (u : (Σ τ : T, Fin (rr τ)) → Fin d → R)
    (hu : ∀ l a, (dAct k B a).mulVec (fun j => algebraMap R k (u l j)) = σ l.1 a • fun j => algebraMap R k (u l j))
    (n : ℕ) (a : T → ℕ → ℕ) (P : MvPolynomial (Letter T rr n) k)
    (hP : P ∈ HaO rr n k (algebraMap R k).range cc isX a)
    (f : Fin n → PS k 1 d) (hf : ∀ b, TB.IntAA (R := R) k (f b)) :
    ∑ mo ∈ P.support, P.coeff mo * ∏ b, B.nabVal k h w0 m (f b) (fun ℓ j => algebraMap R k (u ℓ j))
      (MvPolynomial.monomial (colL rr n mo b) 1) ∈ (algebraMap R k).range := by sorry
