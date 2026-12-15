-- Prove2me | Theorems.hex_75.hex_f7.Thm_Young_Hybrid_youngBound2_of_smooth
-- name    : Young.Hybrid.youngBound2_of_smooth
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:19.658226+00:00
-- url     : https://prove2.me/theorems/75f75502-4d27-5348-873e-5b4417dd6449
-- title:
--   A bound for the smooth sum bounds Delta_2
-- statement:
--   A bound for the smooth sum bounds $\Delta _2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SmoothWeight`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/SmoothWeight.lean#L163-L167

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.youngBound2_of_smooth (w : YWeight) {Q T N D : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (h : ∀ α : ℕ × ℕ → ℂ, smoothSum w Q k T N α ≤ D * ∑ p ∈ pairs N, ‖α p‖ ^ 2) :
    YoungBound2 Q k T N D := by sorry
