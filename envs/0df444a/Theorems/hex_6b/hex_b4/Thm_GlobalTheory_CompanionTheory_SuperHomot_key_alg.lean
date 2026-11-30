-- Prove2me | Theorems.hex_6b.hex_b4.Thm_GlobalTheory_CompanionTheory_SuperHomot_key_alg
-- name    : GlobalTheory.CompanionTheory.SuperHomot.key_alg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:30.346615+00:00
-- url     : https://prove2.me/theorems/6bb4fede-b115-5546-bc0d-bdefe9ee3e45
-- title:
--   Super Homot: key alg
-- statement:
--   The Super Homot construction uses the key alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeHomotopy.lean#L53-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeHomotopy.lean#L53-L108

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_fc.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuperHomot
variable {I : Type} [Fintype I] [DecidableEq I]

theorem GlobalTheory.CompanionTheory.SuperHomot.key_alg {W : Type*} [Ring W] [Algebra ℂ W] (tr : W →ₗ[ℂ] ℂ) (htr : ∀ X Y, tr (X * Y) = tr (Y * X))
    (e c L1 L2 : I → W) (Γ Sv k : W) (s : ℂ) (x : I → ℂ)
    (hec : ∀ i j, e i * c j + c j * e i = if i = j then 1 else 0)
    (hΓc : ∀ i, Γ * c i = -(c i * Γ))
    (hΓS : Γ * Sv = Sv * Γ) (hSe : ∀ i, Sv * e i = s • (e i * Sv))
    (hΓL : ∀ i, Γ * L2 i = L2 i * Γ)
    (hch : ∑ i, e i * L1 i + ∑ i, L2 i * e i = 0) :
    tr (Γ * (∑ i, e i * Sv * c i) * k) + tr (Γ * Sv * ∑ i, x i • L1 i) =
      ∑ i, (tr (Γ * e i * Sv * c i * k) +
        tr (Γ * e i * Sv * (∑ j, x j • c j) * (s • L1 i + L2 i))) := by sorry
