-- Prove2me | Theorems.hex_57.hex_dc.Thm_Auto_aux_doublyCancellativeCauchySchwarz_bound_succSucc
-- name    : Auto.aux_doublyCancellativeCauchySchwarz_bound_succSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:59.911567+00:00
-- url     : https://prove2.me/theorems/57dc8ba1-de48-4ca9-bc25-7b72e180ca43
-- title:
--   Auto: aux doubly Cancellative Cauchy Schwarz bound succ Succ
-- statement:
--   Auxiliary successor-normalized proof of Proposition
--   `Auto.doublyCancellativeKernel_memW0`.  It isolates the `n = k + 2`
--   coordinate normalization used by `doublyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8969-L9108
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8969-L9108

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_doublyCancellativeCauchySchwarz_bound_succSucc
    (k J : ℕ) (hJ : 1 ≤ J) (rho : Fin J → KKernel (k + 1))
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j))
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ)
    (hF : F ∈ normalizedFunctionTuples (k + 1 + 1)) :
    |prismBrascampLiebForm (k + 1 + 1) (k + 1) (by omega) (by omega)
      (doublyCancellativeKernel (k + 1 + 1) J rho phi) (fun i x => F i x)| ≤
      sSup (Set.range (fun G : NormalizedFunctionTuple (k + 1 + 1) =>
        |prismBrascampLiebForm (k + 1 + 1) (k + 1 + 1) (by omega) le_rfl
          (doublyCancellativeLift (k + 1 + 1) J (by omega) rho phi)
          (fun i x => G.1 i x)|)) := by sorry
