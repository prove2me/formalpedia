-- Prove2me | Theorems.hex_8c.hex_46.Thm_GlobalTheory_T_pullback_preserves_line_bundle_flag
-- name    : GlobalTheory.T.pullback_preserves_line_bundle_flag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:01:33.663317+00:00
-- url     : https://prove2.me/theorems/8c46d07a-a275-544f-9175-039ba98a39f4
-- title:
--   T: pullback preserves line bundle flag
-- statement:
--   The T construction uses the pullback preserves line bundle flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesLineBundleFlagStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesLineBundleFlagStatement.lean#L12-L13

import Mathlib
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_b3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlagStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pullback_preserves_line_bundle_flag : ∀ (X Y : Scheme.{0}) (f : Y ⟶ X) (E : X.Modules) (l : List (LB X)), HasFlag E l → HasFlag ((Scheme.Modules.pullback f).obj E) (l.map fun L => L.pull f) := by sorry
