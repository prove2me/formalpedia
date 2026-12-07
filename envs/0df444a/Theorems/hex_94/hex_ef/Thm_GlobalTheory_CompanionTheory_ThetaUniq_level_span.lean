-- Prove2me | Theorems.hex_94.hex_ef.Thm_GlobalTheory_CompanionTheory_ThetaUniq_level_span
-- name    : GlobalTheory.CompanionTheory.ThetaUniq.level_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:04.600372+00:00
-- url     : https://prove2.me/theorems/94ef2be8-2577-5be3-a382-564f70655f31
-- title:
--   Theta Uniq: level span
-- statement:
--   The Theta Uniq construction uses the level span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/AdelicCharacterRationalDual.lean#L439-L470
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/AdelicCharacterRationalDual.lean#L439-L470

import Mathlib
import Definitions.hex_26.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualImports
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory Complex
open scoped Real TensorProduct Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaUniq
variable (F : Type) [Field F] [NumberField F]
variable {F} [LocallyCompactSpace (AdeleRing (𝓞 F) F)] [Invertible (2 : AdeleRing (𝓞 F) F)] {κ : Type} [Fintype κ]
  {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} {l : ((κ → AdeleRing (𝓞 F) F) → ℂ) →ₗ[ℂ] ℂ}

theorem GlobalTheory.CompanionTheory.ThetaUniq.level_span
    (htr : ∀ d : κ → F, ∀ Φ ∈ schA F κ,
      l (fun x => Φ (x + fun i => algebraMap F (AdeleRing (𝓞 F) F) (d i))) = l Φ)
    {N : ℕ} (hN : 0 < N) {c : ℂ} (hc : ∀ f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ,
      l (pureA F f (cosetInd F N 0)) = c * thetaSum F (pureA F f (cosetInd F N 0)))
    (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ) {g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ}
    (hg : g ∈ Submodule.span ℂ (Set.range fun d : κ → F => cosetInd F N d)) :
    pureA F f g ∈ schA F κ ∧ l (pureA F f g) = c * thetaSum F (pureA F f g) := by sorry
