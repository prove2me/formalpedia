-- Prove2me | Theorems.hex_ae.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_ChartHom_exists_hom_adjoin_inv
-- name    : GlobalTheory.CompanionTheory.Ar.ChartHom.exists_hom_adjoin_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:40:44.78195+00:00
-- url     : https://prove2.me/theorems/aee04858-2e1f-4289-bbd9-cb6dad3271c9
-- title:
--   Chart Hom: exists hom adjoin inv
-- statement:
--   The Chart Hom construction uses the exists hom adjoin inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsHomAdjoinInv.lean#L7-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsHomAdjoinInv.lean#L7-L85

import Mathlib
import Definitions.hex_4f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsHomAdjoinInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartHom

theorem GlobalTheory.CompanionTheory.Ar.ChartHom.exists_hom_adjoin_inv {σ Ω R : Type*} [Field Ω] [CharZero Ω] [CommRing R]
    (u : σ → Ω) (θ : MvPolynomial σ ℚ →+* R)
    (hker : ∀ G : MvPolynomial σ ℚ, aeval u G = (0 : Ω) → θ G = 0)
    (F : MvPolynomial σ ℚ) (hF : IsUnit (θ F))
    (S : Subalgebra ℚ Ω) (hS : S = Algebra.adjoin ℚ (insert (aeval u F : Ω)⁻¹ (Set.range u))) :
    ∃ ψ : S →+* R, ∀ (G : MvPolynomial σ ℚ) (s : S), (s : Ω) = aeval u G → ψ s = θ G := by sorry
