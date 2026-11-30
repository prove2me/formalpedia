-- Prove2me | Theorems.hex_b2.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_FlagFrames_eq_span_sigma
-- name    : GlobalTheory.CompanionTheory.Ar.FlagFrames.eq_span_sigma
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:50:51.249442+00:00
-- url     : https://prove2.me/theorems/b239aa36-8921-5ef5-aaa2-577c31dcade7
-- title:
--   Flag Frames: eq span sigma
-- statement:
--   The Flag Frames construction uses the eq span sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFlagBasisAtStalk.lean#L57-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFlagBasisAtStalk.lean#L57-L82

import Mathlib
import Definitions.hex_65.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSubFibreSubFib
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
import Definitions.hex_70.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConstStalk
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_c5.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFlagBasisAtStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagFrames

theorem GlobalTheory.CompanionTheory.Ar.FlagFrames.eq_span_sigma {Ω : Type} [Field Ω] (R : Subring Ω) {Li : Type} [AddCommGroup Li] [Module Ω Li]
    {O : Type} [CommRing O] (ρ : O →+* Module.End Ω Li) {I : Type} [DecidableEq I] (σ : I → (O →+* Ω))
    (Λ : Submodule R Li) (hst : ∀ a, ∀ e ∈ Λ, ρ a e ∈ Λ) (hval : ∀ s a, σ s a ∈ R)
    (hinv : ∀ s s' a, σ s a ≠ σ s' a → (σ s a - σ s' a)⁻¹ ∈ R)
    (hsep : ∀ s s', s ≠ s' → ∃ a, σ s a ≠ σ s' a)
    (hspan : ⨆ s, eigSp ρ (σ s) = ⊤) {r : I → ℕ} (b : ∀ s, Fin (r s) → Li)
    (hb : ∀ s, Λ ⊓ (eigSp ρ (σ s)).restrictScalars R = Submodule.span R (Set.range (b s))) :
    Λ = Submodule.span R (Set.range fun q : Σ s, Fin (r s) => b q.1 q.2) := by sorry
