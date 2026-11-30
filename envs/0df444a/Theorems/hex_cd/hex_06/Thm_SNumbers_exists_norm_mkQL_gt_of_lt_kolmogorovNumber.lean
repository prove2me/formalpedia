-- Prove2me | Theorems.hex_cd.hex_06.Thm_SNumbers_exists_norm_mkQL_gt_of_lt_kolmogorovNumber
-- name    : SNumbers.exists_norm_mkQL_gt_of_lt_kolmogorovNumber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T04:58:14.555865+00:00
-- url     : https://prove2.me/theorems/cd06474c-d4d6-4269-b123-3993cf3b605d
-- title:
--   SNumbers: exists norm mk QL gt of lt kolmogorov Number
-- statement:
--   **Iterative point selection for the Kolmogorov numbers (dual).** If `c < dₖ(S)` and `V` is a
--   subspace of `Y` of dimension `≤ k`, there is `x` with `‖x‖ ≤ 1` and `‖π_V(S x)‖ > c`
--   (since `dₖ(S) ≤ ‖π_V ∘ S‖`).
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Inequalities.lean#L693-L698
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Inequalities.lean#L693-L698

module
public import Definitions.hex_c5.hex_c4.Def_SNumbers_Hilbert
public import Definitions.hex_26.hex_db.Def_SNumbers_Uniqueness
public import Definitions.hex_ab.hex_cb.Def_SNumbers_Bernstein
public import Definitions.hex_ea.hex_a1.Def_SNumbers_Gelfand
public import Definitions.hex_14.hex_0c.Def_SNumbers_Kolmogorov
public import Definitions.hex_fc.hex_99.Def_SNumbers_SingularValuesFinDim
public import Definitions.hex_ce.hex_de.Def_BasicResults_GarlingGordon
public import Definitions.hex_4b.hex_d9.Def_BasicResults_KadetsSnobar
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Definitions.hex_89.hex_07.Def_SNumbers_Inequalities
set_option autoImplicit true
@[expose] public section
public section
universe u
open ContinuousLinearMap
open SNumbers
variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [CompleteSpace X] [CompleteSpace Y]
omit [CompleteSpace X] [CompleteSpace Y]

theorem SNumbers.exists_norm_mkQL_gt_of_lt_kolmogorovNumber (S : X →L[𝕜] Y) {k : ℕ} {V : Submodule 𝕜 Y}
    (hV_rank : Module.rank 𝕜 V ≤ (k : Cardinal)) {c : ℝ} (hc : c < kolmogorovNumber S k) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ c < ‖V.mkQL (S x)‖ := by sorry
