-- Prove2me | Theorems.hex_75.hex_f1.Thm_Formalism_CoboundaryTransfers_WachMod_d1_smul
-- name    : Formalism.CoboundaryTransfers.WachMod_d1_smul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:44:58.446962+00:00
-- url     : https://prove2.me/theorems/75f1da4e-cba7-46f2-99c7-fec0351df860
-- title:
--   Coboundary Transfers: Wach Mod d1 smul
-- statement:
--   The Coboundary Transfers construction uses the Wach Mod d1 smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CoboundaryTransfers/GammaStableTransfers/DiffOneSmulOfTower.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CoboundaryTransfers/GammaStableTransfers/DiffOneSmulOfTower.lean#L45-L47

import Definitions.hex_93.hex_c6.Def_Formalism_CoboundaryTransfers_StatementAPI
import Definitions.hex_c5.hex_1f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_DiffOneSmulOfTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.CoboundaryTransfers
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {B : Base O A} {M : ℕ}
  {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]
  {D' : Type} [AddCommGroup D'] [Module A D'] [Module O D'] [IsScalarTower O A D']

theorem Formalism.CoboundaryTransfers.WachMod_d1_smul (W : WachMod B M D) (r : O) (y z : D) :
    W.d1 (r • y) (r • z) = r • W.d1 y z := by sorry
