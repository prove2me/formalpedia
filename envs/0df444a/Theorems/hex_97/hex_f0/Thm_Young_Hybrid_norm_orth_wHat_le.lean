-- Prove2me | Theorems.hex_97.hex_f0.Thm_Young_Hybrid_norm_orth_wHat_le
-- name    : Young.Hybrid.norm_orth_wHat_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:50.405687+00:00
-- url     : https://prove2.me/theorems/97f052fd-adbb-5d02-bbfe-4796329ae47e
-- title:
--   The t-integrated bilinear bound
-- statement:
--   **The $t$-integrated bilinear bound**: with $G = ½ (orthG A + orthG B)$, $\varphi (m) |Σ_{x,y} 1[orth] A_x \bar B_y W_T(L)| \le  B (\int _{T/2} G + \int _T G + \int _{2T} G)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Prop53Bound`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Bound.lean#L146-L212

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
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
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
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

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.norm_orth_wHat_le (w : YWeight) {T B : ℝ} (hT : 0 < T) (hB : ∀ x, w.w x ≤ B)
    {m : ℕ} [NeZero m] (N : ℝ) (A A' : ℕ × ℕ → ℂ) :
    (m.totient : ℝ) * ‖∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if orthCond m x y then A x * conj (A' y) * wHat w T (logRatio x y) else 0‖ ≤
      B * ((∫ t in dyadic (T / 2), (orthG m N A t + orthG m N A' t) / 2) +
        (∫ t in dyadic T, (orthG m N A t + orthG m N A' t) / 2) +
        ∫ t in dyadic (2 * T), (orthG m N A t + orthG m N A' t) / 2) := by sorry
