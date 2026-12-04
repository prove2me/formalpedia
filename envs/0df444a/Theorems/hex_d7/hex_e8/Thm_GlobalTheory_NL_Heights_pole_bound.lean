-- Prove2me | Theorems.hex_d7.hex_e8.Thm_GlobalTheory_NL_Heights_pole_bound
-- name    : GlobalTheory.NL.Heights.pole_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:18:28.50179+00:00
-- url     : https://prove2.me/theorems/d7e841d2-b746-5626-8697-492f300f310b
-- title:
--   Heights: pole bound
-- statement:
--   The Heights construction uses the pole bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeHeightsFromHodgeJumps.lean#L228-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeHeightsFromHodgeJumps.lean#L228-L269

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLattice
import Definitions.hex_41.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineFrobeniusBijOnLettersDirectSum
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Definitions.hex_bd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionsStdBelowLevel
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Definitions.hex_3d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.Heights
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
variable {M : Type} [AddCommGroup M] [Module LL M]

theorem GlobalTheory.NL.Heights.pole_bound (hunit : IsUnit (algebraMap (LetA O n) W.EE W.Q)) {ι : Type} [Fintype ι]
    (nb : Module.Basis ι (LetA O n) ↥(W.N T)) (P : ZMod n → LL → Prop)
    (hdiv : ∀ (k : ℕ) (a : LetA O n), (∀ i ζ, P i ζ → a ∈ van W i ζ k) → W.Q ^ k ∣ a)
    (e : ZMod n → LL → ↥(W.N T) → ℤ → M)
    (hsm : ∀ i ζ a x, e i ζ (a • x) = conv (W.lev i ζ a) (e i ζ x))
    (Λ : ZMod n → LL → Submodule LL (ℤ → M))
    (hkey : ∀ i ζ, P i ζ → ∀ (y : ↥(W.N T)) (k : ℕ), (∃ f ∈ Λ i ζ, ∀ j : ℤ, e i ζ y j = f (j - k)) →
      ∀ j, nb.repr y j ∈ van W i ζ k)
    (D : Submodule LL M) (i : ZMod n) (μ : ℕ) (hmem : ∀ ζ x k, e i ζ x k ∈ D)
    (hlo : ∀ ζ, P i ζ → ∀ f : ℤ → M, (∀ k, f k ∈ D) → (∀ k < (μ : ℤ), f k = 0) → f ∈ Λ i ζ)
    (hφ : ∀ ζ, P i ζ → ∀ (x : ↥(W.N T)) (m : ℕ) (hx : W.Q ^ m • W.φD T x ∈ W.N T), ∀ j < (m : ℤ),
      e i ζ ⟨_, hx⟩ j = 0)
    (x : W.DD T) (hx : x ∈ W.Nl T (i - 1)) : W.Q ^ μ • W.φD T x ∈ W.N T := by sorry
