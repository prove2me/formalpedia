-- Prove2me | Theorems.hex_b8.hex_fe.Thm_Auto_bootstrap
-- name    : Auto.bootstrap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:06:10.123136+00:00
-- url     : https://prove2.me/theorems/b8fe42b7-e5af-5150-8ac6-c1944c049565
-- title:
--   Auto: bootstrap
-- statement:
--   **Lemma (Bootstrapping).**
--
--   Let $\phi:\mathbb{R}\to \mathbb{R}$ be a Schwartz function.
--   Then
--
--   $$
--   \|A_{t}(\phi)\|^2_{V_{2,J}(t\in 2^{\mathbb{Z}}; L^2)} \le  4 \cdot \sup \sum_{\ell\in [J)}
--   \|A_{2^{k_{\ell}}}(\phi)\|^2_2
--   $$
--
--   where the supremum is over all sequences of integers $k_0<\cdots <k_{J-1}$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2712-L2731
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2712-L2731

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.bootstrap {n : ℕ} (hn : 2 ≤ n) (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) (J : ℕ) :
    twistedDyadicVariationEnergy (fun x ↦ phi x) (fun i x ↦ f i x) J ≤
      4 * ⨆ ks : {u : Fin J → ℤ // StrictMono u},
        ∑ j, eLpNorm
          (twistedAverageAtScale ((2 : ℝ) ^ (ks.1 j)) (fun x ↦ phi x)
            (fun i x ↦ f i x)) 2 volume ^ 2 := by sorry
