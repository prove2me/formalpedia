-- Prove2me | Theorems.hex_ac.hex_0a.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_le_of_X_pow_smul_le
-- name    : GlobalTheory.NL.FrobeniusMatrixUniqueness.le_of_X_pow_smul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:50:47.772943+00:00
-- url     : https://prove2.me/theorems/ac0aa343-a654-591e-b292-4e3638cea8c2
-- title:
--   Frobenius Matrix Uniqueness: le of X pow smul le
-- statement:
--   The Frobenius Matrix Uniqueness construction uses the le of X pow smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleUniquenessCharacterisation.lean#L162-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleUniquenessCharacterisation.lean#L162-L240

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFreeLatticeEqWachLatticeInvertXStatement
import Definitions.hex_b5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleUniquenessCharacterisation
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
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FrobeniusMatrixUniqueness
open Formalism.MainNotions.DeltaInvariantLattices
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem GlobalTheory.NL.FrobeniusMatrixUniqueness.le_of_X_pow_smul_le
    (hmat : ∀ (r a m m' : ℕ) (B G G₁ Pm P₁ P₁' : Matrix (Fin r) (Fin r) (LetA O n)),
      (∀ i j, (G - 1) i j ∈ Ideal.span {(letπ : LetA O n)}) →
      (∀ i j, (G₁ - 1) i j ∈ Ideal.span {(letπ : LetA O n)}) →
      (W.X ^ a) • (G * B.map (W.γA W.gam)) = (W.γA W.gam W.X ^ a) • (B * G₁) →
      P₁ * P₁' = (W.Q ^ m') • (1 : Matrix (Fin r) (Fin r) (LetA O n)) →
      Pm * B.map W.φA = (W.Q ^ m) • (B * P₁) → ∀ i j, W.X ^ a ∣ B i j)
    {M M₁ : Submodule (LetA O n) (W.DD T)} {r : ℕ}
    (bM : Module.Basis (Fin r) (LetA O n) ↥M) (bM₁ : Module.Basis (Fin r) (LetA O n) ↥M₁)
    (hγ : ∀ x ∈ M, ∃ y ∈ M, W.γ T x - x = (letπ : LetA O n) • y)
    (hφ : ∀ x ∈ M, ∃ k : ℕ, W.Q ^ k • W.φD T x ∈ M)
    (hγ₁ : ∀ x ∈ M₁, ∃ y ∈ M₁, W.γ T x - x = (letπ : LetA O n) • y)
    (hφ₁ : ∀ x ∈ M₁, ∃ k : ℕ, W.Q ^ k • W.φD T x ∈ M₁)
    (hφinv₁ : ∀ y ∈ M₁, ∃ k : ℕ, W.Q ^ k • y ∈ φspan W T M₁)
    (a : ℕ) (ha : ∀ x ∈ M₁, W.X ^ a • x ∈ M) : M₁ ≤ M := by sorry
