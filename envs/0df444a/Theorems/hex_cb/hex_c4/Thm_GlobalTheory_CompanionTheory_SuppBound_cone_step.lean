-- Prove2me | Theorems.hex_cb.hex_c4.Thm_GlobalTheory_CompanionTheory_SuppBound_cone_step
-- name    : GlobalTheory.CompanionTheory.SuppBound.cone_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:41.456779+00:00
-- url     : https://prove2.me/theorems/cbc4d903-6d6f-5956-970f-9343b963ef7f
-- title:
--   Supp Bound: cone step
-- statement:
--   The Supp Bound construction uses the cone step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L282-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L282-L298

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SuppBound.cone_step {P Q c : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) {s M K₀ T' : ℝ}
    (hT : (T' • P - 1).PosSemidef) (hc : c = s • P + (1 - s) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (h1 : (M • Q - c).PosSemidef) (h2 : (M • c - Q).PosSemidef) (h3 : (1 - s) * T' ≤ K₀)
    (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1) (hM : 1 ≤ M) (hK : 0 ≤ K₀) :
    ((M * (2 + K₀)) • Q - P).PosSemidef ∧ ((M * (2 + K₀)) • P - Q).PosSemidef := by sorry
