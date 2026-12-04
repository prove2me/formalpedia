-- Prove2me | Theorems.hex_81.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_frame_change
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr.frame_change
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:11:47.971361+00:00
-- url     : https://prove2.me/theorems/8172dbe6-30b0-5a3a-a0dc-7a7b47eb219f
-- title:
--   Hodge Fr: frame change
-- statement:
--   The Hodge Fr construction uses the frame change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmTypeExteriorLatticeComparison.lean#L162-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmTypeExteriorLatticeComparison.lean#L162-L232

import Definitions.hex_62.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeExteriorLatticeComparison
import Mathlib

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr.frame_change : ∀ (X X' : Scheme.{0}) (Ω Ω' : Type) [Field Ω] [Field Ω'] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (f : X' ⟶ X) (i : Ω →+* Ω') (E F : Type) [AddCommGroup E] [Module Ω E] [AddCommGroup F] [Module Ω' F] (j : E →+ F) (L : Lat ξ E) (V : Lat ξ' F) (p' : Cpt ξ') (h : genPt ξ ⤳ f p'.1) (n : ℕ) (b : Fin n → E) (bp : Fin n → F), Dominates ξ' ξ f i → IsCptGen ξ' → IsExtOver i j → L.IsFrameAt b ⟨f p'.1, h⟩ → V p' = L.pull ξ' f j p' → V.IsFrameAt bp p' → ∃ T S : Matrix (Fin n) (Fin n) (X'.presheaf.stalk p'.1), T * S = 1 ∧ (∀ a, j (b a) = ∑ k, genMap ξ' p' (T a k) • bp k) ∧ ∀ k, bp k = ∑ a, genMap ξ' p' (S k a) • j (b a) := by sorry
