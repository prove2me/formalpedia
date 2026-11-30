-- Prove2me | Theorems.hex_d2.hex_37.Thm_PositivityTheory_HtPt_Flagb_exists_basis_frames
-- name    : PositivityTheory.HtPt.Flagb.exists_basis_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:25.214227+00:00
-- url     : https://prove2.me/theorems/d2372221-6241-4e57-b059-0f81288d445c
-- title:
--   Flagb: exists basis frames
-- statement:
--   The Flagb construction uses the exists basis frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L163-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L163-L213

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
variable {o Ω L : Type} [CommRing o] [Field Ω] [Algebra o Ω] {A : Subalgebra o Ω} [AddCommGroup L] [Module Ω L]

theorem PositivityTheory.HtPt.Flagb.exists_basis_frames (P : L →ₗ[Ω] L) {r : ℕ} (b₀ : Fin r → L)
    (hP : ∀ e, P e ∈ Submodule.span Ω (Set.range b₀)) (hP' : ∀ e ∈ Submodule.span Ω (Set.range b₀), P e = e)
    (N : Submodule A (Module.Dual Ω L)) (hN : ∀ w ∈ N, w ∘ₗ P = w) (d : Ω) (hd : d ≠ 0) (g : Fin r → Ω)
    (hg : ∀ i, g i ≠ 0) (h : ∀ m : Ideal A, m.IsMaximal → LocFrame m P b₀ N d g) :
    ∃ n : Module.Basis (Fin r) A N, ∀ i, (∀ j < i, (n i).1 (b₀ j) = 0) ∧ (n i).1 (b₀ i) = (d * g i)⁻¹ := by sorry
