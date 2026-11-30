-- Prove2me | Theorems.hex_c6.hex_95.Thm_BKAR_grownForestCubeSectorSum_choice_independent
-- name    : BKAR.grownForestCubeSectorSum_choice_independent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:07:40.623653+00:00
-- url     : https://prove2.me/theorems/c6951f8f-afef-4b9d-b3f9-d60484e96b36
-- title:
--   BKAR: grown Forest Cube Sector Sum choice independent
-- statement:
--   The total grown-representative closed-sector sum is independent of the auxiliary
--   active-extension choices. This is the honest global choice-independence fact
--   available from the proved BKAR identity without assuming path-data
--   proof-irrelevance for individual same-edge `Forest` representatives.
--
--   Source: https://github.com/scottnarmstrong/BKARForestFormula/blob/a07f44a534240fe6339558951dd78a19e4ef7c51/BKAR/Formula.lean#L197-L204
-- source:
--   https://github.com/scottnarmstrong/BKARForestFormula/blob/a07f44a534240fe6339558951dd78a19e4ef7c51/BKAR/Formula.lean#L197-L204

import Definitions.hex_c6.hex_ea.Def_BKAR_OrderedAssembly_ForestIndexCube
import Definitions.hex_c2.hex_93.Def_BKAR_OrderedAssembly_AllBranchesSmoothness
import Definitions.hex_ed.hex_fd.Def_BKAR_Formula
set_option autoImplicit false
noncomputable section
open BKAR
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem BKAR.grownForestCubeSectorSum_choice_independent
    (choices₁ choices₂ : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    grownForestCubeSectorSum choices₁ ρ =
      grownForestCubeSectorSum choices₂ ρ := by sorry
