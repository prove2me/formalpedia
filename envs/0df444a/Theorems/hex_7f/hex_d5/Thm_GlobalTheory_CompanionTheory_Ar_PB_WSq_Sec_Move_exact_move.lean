-- Prove2me | Theorems.hex_7f.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_exact_move
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move.exact_move
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:38:51.583143+00:00
-- url     : https://prove2.me/theorems/7fd5d4e1-9fc9-5a1e-a023-a03a878ea5d8
-- title:
--   Move: exact move
-- statement:
--   The Move construction uses the exact move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentFrameComparison.lean#L276-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentFrameComparison.lean#L276-L299

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_17.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacChange
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_46.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentFrameComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move.exact_move {M : FlagModel y Ψ N j} {F₁ F₂ : FrameData ι Ψ N M.Ω M.blk}
    {zb : (Σ k, baseIdx ι M.blk k) → ℂ} (hz : zb ∈ mcPts (mCoordIdeal M.x)) (h1 : ∀ k, zb ⟨k, F₁.c k⟩ ≠ 0)
    (h2 : ∀ k, zb ⟨k, F₂.c k⟩ ≠ 0) (τ : Ψ) (i : Fin N) {S h' : Matrix (Fin N) (Fin N) ℂ} {z : (Σ k, ι k) → ℂ}
    (hd : detFac j i S ≠ 0) (hb : basePart M.blk z = zb)
    (hs : ∀ k, M.blk (τ, i) = some k → ∀ m : ι k, detFac j i S * plk M F₁ zb i ⟨k, m⟩ (S * h') =
      (∏ k', zeta M zb F₁ F₂ k' ^ M.b (τ, i) k') * plk M F₂ zb i ⟨k, m⟩ h')
    (hex : M.ExactAt F₂ (τ, i) z h') :
    M.ExactAt F₁ (τ, i) (fun q => cc M τ (zeta M zb F₁ F₂) S q.1 * z q) (S * h') := by sorry
