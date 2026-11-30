-- Prove2me | Theorems.hex_a5.hex_2a.Thm_LateralTheory_E_H0Kernel_map_gen
-- name    : LateralTheory.E.H0Kernel.map_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:19:39.620817+00:00
-- url     : https://prove2.me/theorems/a52a0214-575e-4d14-aa64-175e36972e7e
-- title:
--   H0 Kernel: map gen
-- statement:
--   The H0 Kernel construction uses the map gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BoundaryKernel/Formal.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BoundaryKernel/Formal.lean#L75-L76

import Mathlib
import Definitions.hex_92.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel_Formal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Kernel
universe w v u
variable {S : Type u} [Category.{0} S] (J : GrothendieckTopology S) (R : Type 1) [Ring R]
variable {R}

theorem LateralTheory.E.H0Kernel.map_gen {U V W : S} (a : V ⟶ U) (b : W ⟶ V) : ((FP R).map a).app (op W) (gen b) = gen (b ≫ a) := by sorry
