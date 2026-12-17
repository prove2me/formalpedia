-- Prove2me | Theorems.hex_ca.hex_30.Thm_Young_Hybrid_smoothSumSmall_regroup
-- name    : Young.Hybrid.smoothSumSmall_regroup
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:19.143343+00:00
-- url     : https://prove2.me/theorems/ca30c0b6-950d-5554-b424-3621b623769c
-- title:
--   S_{<=Y} regrouped (smoothSumSmall_regroup)
-- statement:
--   **$S_{\le Y}$ regrouped**, after the $t$-integral.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Prop53Regroup`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Regroup.lean#L176-L186

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.smoothSumSmall_regroup (w : YWeight) {Q T N Y : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (α : ℕ × ℕ → ℂ) :
    ((smoothSumP w (k := k) (fun _ ψ ↦ (charSize ψ : ℝ) ≤ Y) Q T N α : ℝ) : ℂ) =
      ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        (if ((x.1 * r : ℕ) : ℝ) ≤ Y ∧ orthCond (r * k) u v then
          ((r * k : ℕ) : ℂ) * charPart α x u v * moduliSum w Q k r x.1 (u.1 * u.2 * v.1 * v.2)
        else 0) * wHat w T (logRatio u v) := by sorry
