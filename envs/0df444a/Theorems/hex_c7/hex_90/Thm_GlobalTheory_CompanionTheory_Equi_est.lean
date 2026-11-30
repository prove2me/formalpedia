-- Prove2me | Theorems.hex_c7.hex_90.Thm_GlobalTheory_CompanionTheory_Equi_est
-- name    : GlobalTheory.CompanionTheory.Equi.est
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:22:11.073298+00:00
-- url     : https://prove2.me/theorems/c790cd77-6e9e-575c-980a-b5a66c9b223a
-- title:
--   Equi: est
-- statement:
--   The Equi construction uses the est property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Equidistribution.lean#L114-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Equidistribution.lean#L114-L155

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_2b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCosetScaledRiemannSumStatement
import Definitions.hex_34.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximationStatement
import Definitions.hex_13.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCongruenceRefinementStatement
import Definitions.hex_86.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetEmptyPlacesLatticeStatement
import Definitions.hex_c0.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetUnitIdealIntegralStatement
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Equidistribution
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Equi
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.Equi.est {ι : Type} (θ : ℝ →+* Ainf F) {S : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    (φ : (ι → Ainf F) → ℝ) (ψ : ∀ v : HeightOneSpectrum (𝓞 F), (ι → Fv F v) → ℝ) (ε δ : ℝ) (hδ : 0 ≤ δ) {A : Set (ι → F)}
    {k : ℕ} (C : Finset (ι → Fv F v)) (A' : (ι → Fv F v) → Set (ι → F))
    (hA : ∀ c ∈ C, ∀ x : ι → F, (x ∈ A ∧ ∀ i, algebraMap F (Fv F v) (x i) - c i ∈ ballV v k) ↔ x ∈ A' c)
    (hap : ∀ y, |ψ v y - ∑ c ∈ C, ψ v c * boxInd v k c y| ≤ δ * ∑ c ∈ C, boxInd v k c y)
    (hs : ∀ c ∈ C, Summable fun x : A' c => term θ S φ ψ ε x.1)
    (hs' : ∀ c ∈ C, Summable fun x : A' c => term θ S (fun y => |φ y|) (fun w y => |ψ w y|) ε x.1) :
    Summable (fun x : A => term θ (insert v S) φ ψ ε x.1) ∧
      |(∑' x : A, term θ (insert v S) φ ψ ε x.1) - ∑ c ∈ C, ψ v c * ∑' x : A' c, term θ S φ ψ ε x.1| ≤
        δ * ∑ c ∈ C, ∑' x : A' c, term θ S (fun y => |φ y|) (fun w y => |ψ w y|) ε x.1 := by sorry
