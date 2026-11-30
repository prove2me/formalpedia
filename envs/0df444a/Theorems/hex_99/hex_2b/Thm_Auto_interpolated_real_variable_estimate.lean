-- Prove2me | Theorems.hex_99.hex_2b.Thm_Auto_interpolated_real_variable_estimate
-- name    : Auto.interpolated_real_variable_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T02:20:41.113229+00:00
-- url     : https://prove2.me/theorems/992b7b44-438e-5013-b777-f43b94f7c315
-- title:
--   Auto: interpolated real variable estimate
-- statement:
--   **Proposition (Interpolated real-variable estimate).**
--
--   Let $n\ge 2$, and let $(p_i)_{i\in[n)}$ satisfy (`exponent polytope sum`) and (`exponent polytope
--   inequalities`). For every $J\ge1$, every $0<t_0<\cdots<t_J$, and every $n$-tuple of complex-valued
--   measurable functions $f_i\in L^{p_i}(\mathbb{R}^n)$,
--
--   $$
--   \sum_{j\in[J)}\|A_{t_{j+1}}(\mathbf1_{[0,1]},\mathbf f)-A_{t_j}(\mathbf1_{[0,1]},\mathbf f)\|_2^2
--   \le 2^{2n}C_{\text{Main twisted theorem}}J^{1-2^{2-n}}
--   \prod_{i\in[n)}\|f_i\|_{p_i}^2.
--   $$
--
--   For the displayed named constants, see `Auto.aux_main_twisted_theorem`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5282-L5299
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5282-L5299

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.interpolated_real_variable_estimate {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hsum : (∑ i, ((p i)⁻¹).toReal) = 1 / 2)
    (hlower : ∀ I : Finset (Fin n), I.Nonempty →
      (2 : ℝ) ^ I.card / (2 : ℝ) ^ (n + 1) ≤ ∑ i ∈ I, ((p i)⁻¹).toReal)
    (J : ℕ) (hJ : 0 < J) (t : Fin (J + 1) → ℝ)
    (ht : StrictMono t) (htpos : ∀ j, 0 < t j)
    (f : Fin n → rteRealVector n → ℂ) (hf : ∀ i, MemLp (f i) (p i) volume) :
    complexEndpointEnergy J t unitIntervalKernel f ≤
      ENNReal.ofReal (C_interpolated_real_variable_estimate n) *
        ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (p i) volume ^ 2 := by sorry
