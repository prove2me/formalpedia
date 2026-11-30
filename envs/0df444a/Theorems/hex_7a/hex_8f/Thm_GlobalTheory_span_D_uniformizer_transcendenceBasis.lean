-- Prove2me | Theorems.hex_7a.hex_8f.Thm_GlobalTheory_span_D_uniformizer_transcendenceBasis
-- name    : GlobalTheory.span_D_uniformizer_transcendenceBasis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:40.173575+00:00
-- url     : https://prove2.me/theorems/7a8f2995-b9bb-56b5-972e-3a2133b2bbaa
-- title:
--   Global Theory: span D uniformizer transcendence Basis
-- statement:
--   The Global Theory construction uses the span D uniformizer transcendence Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentialsSpanOfUniformizerBasis.lean#L13-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentialsSpanOfUniformizerBasis.lean#L13-L73

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_7c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialsSpanOfUniformizerBasis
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
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential IsLocalRing TensorProduct
open GlobalTheory

theorem GlobalTheory.span_D_uniformizer_transcendenceBasis : ∀ (k R : Type) [Field k] [CharZero k] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Algebra k R] [Algebra.EssFiniteType k R] (s : R),
    Irreducible s → ∀ (m : ℕ) (y : Fin m → R),
    IsTranscendenceBasis k (fun j => IsLocalRing.residue R (y j)) →
    Submodule.span R (insert (D k R s) (Set.range fun j => D k R (y j))) = ⊤ := by sorry
