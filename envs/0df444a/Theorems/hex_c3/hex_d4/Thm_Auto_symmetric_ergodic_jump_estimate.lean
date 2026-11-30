-- Prove2me | Theorems.hex_c3.hex_d4.Thm_Auto_symmetric_ergodic_jump_estimate
-- name    : Auto.symmetric_ergodic_jump_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:28:16.668906+00:00
-- url     : https://prove2.me/theorems/c3d4acbb-cc55-4223-8f81-5aee0aa88747
-- title:
--   Auto: symmetric ergodic jump estimate
-- statement:
--   **Theorem (Symmetric ergodic jump estimate).**
--
--   Let $n\ge2$. Let $(X,\Sigma,\mu)$ be a measure space, let $(T_i)_{i\in[n)}$ be mutually commuting
--   measure preserving transformations, and let $(f_i)_{i\in[n)}$ be complex-valued functions in
--   $L^{2n}(X)$. For every $J\ge1$ and positive integers $N_0<\cdots<N_J$,
--
--   $$
--   \sum_{j\in[J)}\|M_{N_{j+1}}(\mathbf f)-M_{N_j}(\mathbf f)\|_2^2
--   \le C_{\text{Symmetric ergodic jump estimate},n}J^{1-2^{2-n}}
--   \prod_{i\in[n)}\|f_i\|_{2n}^2,
--   $$
--
--   where
--
--   $$
--   C_{\text{Symmetric ergodic jump estimate},n}
--   =2^{8n+672}.
--   $$
--
--   For the displayed named constants, see `Auto.symmetric_ergodic_jump_estimate`,
--   `Auto.calderon_transference_external`,
--   `Auto.aux_main_twisted_theorem`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5781-L5815
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5781-L5815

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

theorem Auto.symmetric_ergodic_jump_estimate {n : ℕ} (hn : 2 ≤ n)
    (X : Type u) [MeasurableSpace X] (μ : Measure X)
    (S : aux_ErgodicSystem X μ n) (J : ℕ) (hJ : 0 < J)
    (N : Fin (J + 1) → ℕ) (hN : StrictMono N) (hNpos : ∀ j, 0 < N j)
    (f : Fin n → X → ℂ) (hf : ∀ i, MemLp (f i) (2 * n : ℝ≥0∞) μ) :
    aux_ergodicJumpEnergy S N f ≤
      ENNReal.ofReal (C_symmetric_ergodic_jump_estimate n) *
        ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (2 * n : ℝ≥0∞) μ ^ 2 := by sorry
