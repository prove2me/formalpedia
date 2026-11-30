-- Prove2me | Theorems.hex_a4.hex_c8.Thm_GlobalTheory_CompanionTheory_NormLB_mem_nonzeroLocus_normSec
-- name    : GlobalTheory.CompanionTheory.NormLB.mem_nonzeroLocus_normSec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:47:35.959716+00:00
-- url     : https://prove2.me/theorems/a4c8860e-93b7-44b7-a8b8-253f85b5b88b
-- title:
--   Norm LB: mem nonzero Locus norm Sec
-- statement:
--   The Norm LB construction uses the mem nonzero Locus norm Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L243-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L243-L255

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormLB
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} {L : LB X} {W W' : X.Opens}
variable (q : X ⟶ Y) (N : ∀ V : Y.Opens, Γ(X, q ⁻¹ᵁ V) →* Γ(Y, V))
variable {q N}

theorem GlobalTheory.CompanionTheory.NormLB.mem_nonzeroLocus_normSec (hN : NormRes q N)
    (hB : ∀ (V : Y.Opens) (a : Γ(X, q ⁻¹ᵁ V)) (y : Y), y ∈ V →
      (y ∈ Y.basicOpen (N V a) ↔ ∀ x : X, q x = y → x ∈ X.basicOpen a))
    (hL : L.IsLB) (hc : ∀ y : Y, ∃ c : (normLB q N hL).ι, y ∈ c.1) {n : ℕ} (s : (lbPow L n).Sec) (y : Y) :
    y ∈ nonzeroLocus (normSec hN hL s) ↔ ∀ x : X, q x = y → x ∈ nonzeroLocus s := by sorry
