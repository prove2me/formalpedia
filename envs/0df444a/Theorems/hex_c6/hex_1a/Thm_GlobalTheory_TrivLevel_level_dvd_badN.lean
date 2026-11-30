-- Prove2me | Theorems.hex_c6.hex_1a.Thm_GlobalTheory_TrivLevel_level_dvd_badN
-- name    : GlobalTheory.TrivLevel.level_dvd_badN
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:09:13.785343+00:00
-- url     : https://prove2.me/theorems/c61af314-7896-57c7-b9fb-c51a8545d79a
-- title:
--   Triv Level: level dvd bad N
-- statement:
--   The Triv Level construction uses the level dvd bad N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/LevelDvdBadN.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/LevelDvdBadN.lean#L10-L11

import Mathlib
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_98.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LevelDvdBadN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TrivLevel

theorem GlobalTheory.TrivLevel.level_dvd_badN (D : D7) {p : ℕ} (hp : p ∈ D.host.levelPrimes) : p ∣ badN D := by sorry
