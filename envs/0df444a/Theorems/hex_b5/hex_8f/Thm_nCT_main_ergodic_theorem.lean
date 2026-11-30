-- Prove2me | Theorems.hex_b5.hex_8f.Thm_nCT_main_ergodic_theorem
-- name    : nCT.main_ergodic_theorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T02:24:17.633682+00:00
-- url     : https://prove2.me/theorems/b58f06b8-ccea-515a-8193-11b8abbf7e96
-- title:
--   n CT: main ergodic theorem
-- statement:
--   **Theorem (Main ergodic theorem).**
--
--   Let $n\ge 2$ be an integer and let $r>2^{n-1}$, or $r\ge 2$ if $n=2$.
--   Let $(X,\Sigma,\mu)$ be a $\sigma$-finite measure space,
--   let $(T_j)_{j\in [n)}$ be an $n$-tuple of mutually commuting measure
--   preserving transformations on $X$,
--   and let $\mathbf{f}=(f_j)_{j\in [n)}$ be an $n$-tuple
--   of complex-valued measurable functions on $X$
--   such that $\|f_j\|_{L^{2n}(X)}<\infty$ for all $j\in[n)$.
--   Then $M_N(\mathbf{f})$ is measurable with
--   finite $L^2(X)$ norm for every
--   positive integer $N$ and
--   $$
--    \| M_{N} (\mathbf{f}) \|_{V_{r}(L^2(X))}
--   \le C_{n,r}
--    \prod_{j\in [n)} \|f_j\|_{2n},
--   $$
--   where the constant is defined in `nCT.C_main_ergodic_theorem`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Theorems.lean#L69-L76
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Theorems.lean#L69-L76

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Definitions.hex_cc.hex_4e.Def_LeanNct_Auto_Tao
public import Definitions.hex_3a.hex_f0.Def_LeanNct_Theorems
set_option autoImplicit true
@[expose] public section
open nCT
public section
noncomputable section
open MeasureTheory Set ENNReal Filter
open scoped SchwartzMap Topology
variable {n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem nCT.main_ergodic_theorem (hn : 2 ≤ n) {r : ℝ} (hr : 2 ^ (n - 1) < r ∨ (n = 2 ∧ 2 ≤ r))
    [SigmaFinite μ] {T : Fin n → X → X} (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (hT' : ∀ i j x, (T i) (T j x) = (T j) (T i x)) {f : Fin n → X → ℂ}
    (hf : ∀ i, MemLp (f i) (2 * n) μ) :
    ∀ N, MemLp (multipleErgodicAverage f T N) 2 μ ∧
    variationSeminorm (eLpNorm · 2 μ) r (multipleErgodicAverage f T)
      ≤ C_main_ergodic_theorem n r * ∏ i, eLpNorm (f i) (2 * n) μ := by sorry
