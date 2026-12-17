-- Prove2me | Theorems.hex_a8.hex_9a.Thm_Young_Hybrid_BetaOK_exists_bound
-- name    : Young.Hybrid.BetaOK.exists_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:25.554109+00:00
-- url     : https://prove2.me/theorems/a89a7f91-08b8-5bec-83f5-7de971c63e05
-- title:
--   Compactly supported coefficients vanish outside a common interval
-- statement:
--   Compactly supported coefficients vanish outside a common interval.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilBlocks`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilBlocks.lean#L96-L110

import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

set_option maxHeartbeats 10000000
open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}

theorem Young.Hybrid.BetaOK.exists_bound {β : ι → ℝ → ℂ} (h : BetaOK β) (J : Finset ι) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j ∈ J, ∀ t, R < |t| → β j t = 0 := by sorry
