-- Prove2me | Theorems.hex_b8.hex_9c.Thm_Auto_aux_measurePreserving_lastFibreEquiv
-- name    : Auto.aux_measurePreserving_lastFibreEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:24:30.200693+00:00
-- url     : https://prove2.me/theorems/b89c6da3-1ac5-54d5-adbd-01198df2157b
-- title:
--   Auto: aux measure Preserving last Fibre Equiv
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1500-L1544
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1500-L1544

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_measurePreserving_lastFibreEquiv (d : ℕ) (s : ℝ) :
    MeasurePreserving (aux_lastFibreEquiv d s)
      (volume : Measure (RealVector (d + 1)))
      ((volume : Measure ℝ).prod (volume : Measure (RealVector d))) := by sorry
