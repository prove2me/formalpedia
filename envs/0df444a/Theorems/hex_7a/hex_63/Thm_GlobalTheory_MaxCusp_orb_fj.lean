-- Prove2me | Theorems.hex_7a.hex_63.Thm_GlobalTheory_MaxCusp_orb_fj
-- name    : GlobalTheory.MaxCusp.orb_fj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:43:06.897239+00:00
-- url     : https://prove2.me/theorems/7a63151a-3c09-5fd0-9478-e8d98286aaa1
-- title:
--   Max Cusp: orb fj
-- statement:
--   The Max Cusp construction uses the orb fj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L250-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L250-L264

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
import Theorems.hex_1c.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeCountable_fd_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)

theorem GlobalTheory.MaxCusp.orb_fj {u : Fin d → Fin r → E} (hu : ∀ i k, herm X.Gm (u i) (u k) = 0) (la : Wt X.Ψ r)
    (a : Fin d → E) {ν : X.Ψ → ℝ} (hν : ∀ p ∈ X.periods la, ∃ k : ℤ, nuForm X ν p = k)
    (P : Frame X.Ψ r → ℂ) (x : Frame X.Ψ r) :
    orb X u (X.fj la (∑ i, a i • u i) ν P) x =
      partialCoeff volume (PeriodLatticeCountable.fd_exists X la).choose (lineMap X (embC X a)) (orb X u P x)
        (nuForm X ν) := by sorry
