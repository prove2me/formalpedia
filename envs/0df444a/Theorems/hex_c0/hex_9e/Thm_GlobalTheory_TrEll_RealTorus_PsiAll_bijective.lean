-- Prove2me | Theorems.hex_c0.hex_9e.Thm_GlobalTheory_TrEll_RealTorus_PsiAll_bijective
-- name    : GlobalTheory.TrEll.RealTorus.PsiAll_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:43:08.201737+00:00
-- url     : https://prove2.me/theorems/c09e7974-65d3-5d89-a01a-1d8ea690692a
-- title:
--   Real Torus: Psi All bijective
-- statement:
--   The Real Torus construction uses the Psi All bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompletionTensorAllRootsMapBijectiveCm.lean#L65-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompletionTensorAllRootsMapBijectiveCm.lean#L65-L95

import Mathlib
import Definitions.hex_70.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CxRootsInjective
import Definitions.hex_b0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletionTensorAllRootsMapBijectiveCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll GlobalTheory.TrEll.RealTorus
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.RealTorus

theorem GlobalTheory.TrEll.RealTorus.PsiAll_bijective : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r : ℕ) (P : PPol σ r) (w : InfinitePlace F) (τ : EmbOver E w), Function.Bijective (PsiAll P τ) := by sorry
