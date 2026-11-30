-- Prove2me | Theorems.hex_53.hex_75.Thm_Auto_aux_inductPositiveTerms_tendsto_eLpNorm_one_tensorSquareExtension_min_partialSum_sub
-- name    : Auto.aux_inductPositiveTerms.tendsto_eLpNorm_one_tensorSquareExtension_min_partialSum_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T02:44:08.568863+00:00
-- url     : https://prove2.me/theorems/53750fee-6525-5c27-9adf-8b348b3efefa
-- title:
--   aux induct Positive Terms: tendsto e Lp Norm one tensor Square Extension min partial Sum sub
-- statement:
--   The aux induct Positive Terms construction uses the tendsto e Lp Norm one tensor Square Extension min partial Sum sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2094-L2239
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2094-L2239

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms

theorem Auto.aux_inductPositiveTerms.tendsto_eLpNorm_one_tensorSquareExtension_min_partialSum_sub
    {k : ℕ} (M : ℤ → MKernel k) (G : ℕ → ℤ → MKernel k)
    (phi : ℤ → ℝ → ℝ)
    (hM : ∀ j, MemW0 (M j))
    (hM_nonneg : ∀ j x, 0 ≤ M j x)
    (hG : ∀ n j, MemW0 (G n j))
    (hG_nonneg : ∀ n j x, 0 ≤ G n j x)
    (hG_sum : ∀ j x, Summable (fun n => G n j x))
    (hM_le : ∀ j x, M j x ≤ ∑' n, G n j x)
    (hphi : ∀ j, MemW0 (phi j))
    (J : {J : ℕ // 0 < J}) :
    Tendsto (fun N : ℕ => eLpNorm
      (fun y =>
        (∑ j ∈ Finset.range J.1,
          tensorSquareExtension (k + 1) (by omega) (Fin.last k)
            (fun x => min (M (j : ℤ) x)
              (∑ n ∈ Finset.range N, G n (j : ℤ) x))
            (phi (j : ℤ)) y) -
          ∑ j ∈ Finset.range J.1,
            tensorSquareExtension (k + 1) (by omega) (Fin.last k)
              (M (j : ℤ)) (phi (j : ℤ)) y) 1 volume) atTop (nhds 0) := by sorry
