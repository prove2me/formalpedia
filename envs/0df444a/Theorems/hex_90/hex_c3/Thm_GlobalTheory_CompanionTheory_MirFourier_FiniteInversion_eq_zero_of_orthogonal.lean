-- Prove2me | Theorems.hex_90.hex_c3.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_eq_zero_of_orthogonal
-- name    : GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.eq_zero_of_orthogonal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:45:11.559856+00:00
-- url     : https://prove2.me/theorems/90c32237-3bdf-5b2a-bc01-8a189f99a992
-- title:
--   Finite Inversion: eq zero of orthogonal
-- statement:
--   The Finite Inversion construction uses the eq zero of orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L16-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L16-L50

import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_de.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelOfSmallBoxCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.MirFourier.FiniteInversion
open GlobalTheory.CompanionTheory.TwistedAverage
variable {G V : Type} [CommGroup G] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.eq_zero_of_orthogonal (ρ : Representation ℂ G V) (L : Subgroup G) {I : Type} [Fintype I]
    [Nonempty I] (θ : I → (L →* ℂˣ)) (K : Subgroup L) [K.FiniteIndex] {v : V}
    (hK : ∀ x ∈ K, ρ (x : G) v = v)
    (hM : ∀ i, ∃ M : Subgroup L, M.FiniteIndex ∧ ∀ (N : Subgroup L) [N.Normal] [Fintype (L ⧸ N)],
      N ≤ M → ∑ q : L ⧸ N, twOrbit ρ L (θ i) v q.out = 0)
    (h1 : ∀ x ∈ K, ∑ i, (((θ i x)⁻¹ : ℂˣ) : ℂ) = Fintype.card I)
    (h0 : ∀ x, x ∉ K → ∑ i, (((θ i x)⁻¹ : ℂˣ) : ℂ) = 0) : v = 0 := by sorry
