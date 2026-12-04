-- Prove2me | Theorems.hex_d7.hex_6b.Thm_GlobalTheory_GeoGraft_Keeps_num
-- name    : GlobalTheory.GeoGraft.Keeps.num
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:03:36.37544+00:00
-- url     : https://prove2.me/theorems/d76bf2b4-037f-58b8-be66-8d6f59e2a256
-- title:
--   Keeps: num
-- statement:
--   The Keeps construction uses the num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GeoTiedPGraft.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GeoTiedPGraft.lean#L40-L43

import Mathlib
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeoTiedPGraft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo NumberField
open GlobalTheory GlobalTheory.GeoGraft
variable {D : D7}

theorem GlobalTheory.GeoGraft.Keeps.num {X X₀ : DivX D} (h : Keeps X X₀) :
    X.kapR = X₀.kapR ∧ X.logLam = X₀.logLam ∧ X.Qp = X₀.Qp ∧ X.QPl = X₀.QPl ∧ HEq X.qv X₀.qv ∧ HEq X.nu X₀.nu ∧
      HEq X.ZQ X₀.ZQ ∧ HEq X.quotientLocalValueFirst X₀.quotientLocalValueFirst ∧ HEq X.typeDim X₀.typeDim := by sorry
