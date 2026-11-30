-- Prove2me | Theorems.hex_c4.hex_ac.Thm_Auto_aux_singlyCancellative_scalarTranslationIntegral
-- name    : Auto.aux_singlyCancellative_scalarTranslationIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:22:10.787284+00:00
-- url     : https://prove2.me/theorems/c4ac25ac-1e82-590b-9708-901c65051cb7
-- title:
--   Auto: aux singly Cancellative scalar Translation Integral
-- statement:
--   Translation invariance of the scalar integral used to form the slice kernel
--   in the B² calculation of Proposition
--   `Auto.singlyCancellativeKernel_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4359-L4363
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4359-L4363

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

theorem Auto.aux_singlyCancellative_scalarTranslationIntegral (c : ℝ) (f : ℝ → ℝ) :
    (∫ q : ℝ, f (c + q)) = ∫ q : ℝ, f q := by sorry
