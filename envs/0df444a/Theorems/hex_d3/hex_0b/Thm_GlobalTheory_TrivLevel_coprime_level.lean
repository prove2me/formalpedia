-- Prove2me | Theorems.hex_d3.hex_0b.Thm_GlobalTheory_TrivLevel_coprime_level
-- name    : GlobalTheory.TrivLevel.coprime_level
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:09:10.924467+00:00
-- url     : https://prove2.me/theorems/d30b3fd2-0fb0-5e87-a63b-4d5ff30a3f2d
-- title:
--   Triv Level: coprime level
-- statement:
--   The Triv Level construction uses the coprime level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/LevelDvdBadN.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/LevelDvdBadN.lean#L26-L37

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

theorem GlobalTheory.TrivLevel.coprime_level {D : D7} (T : Full D) (hF : LawsFull T) (j : ℕ) (hj : InR D j) (n : ℕ) {k : ℕ}
    (hk : Nat.Coprime k (badN D)) : Nat.Coprime k (T.dδ j n).l₂.M := by sorry
