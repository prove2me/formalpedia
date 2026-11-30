-- Prove2me | Theorems.hex_9e.hex_cd.Thm_Auto_aux_measurePreserving_positivityCubePairEquiv
-- name    : Auto.aux_measurePreserving_positivityCubePairEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:01.589378+00:00
-- url     : https://prove2.me/theorems/9ecd0c38-7768-44a2-a567-16533bcfa229
-- title:
--   Auto: aux measure Preserving positivity Cube Pair Equiv
-- statement:
--   Auxiliary Haar preservation of the cube-pair measurable equivalence.  It is
--   the outer change of variables in the positivity proof.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9698-L9710
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9698-L9710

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

theorem Auto.aux_measurePreserving_positivityCubePairEquiv (k : ℕ) (i : Fin (k + 1)) :
    MeasurePreserving (aux_positivityCubePairEquiv k i) volume volume := by sorry
